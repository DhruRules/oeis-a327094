"""Publish and restore compiled project modules from this public proof's GitHub prerelease."""
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import os
import re
import shutil
import subprocess
import zipfile

from source import IMP, REPO, SOURCE_SHA, TAG, digest

EXTENSIONS = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")
MODULE = re.compile(r"A327094(?:\.\w+)+\Z", re.ASCII)
BOT = "github-actions[bot]"
INDEX = ".pages-v2.json"
PREVIOUS = ".pages-v1.json"
LEGACY = ".index.json"


def files(objects, module):
    base = objects.joinpath(*module.split("."))
    return [base.with_suffix(ext) for ext in EXTENSIONS]


def gh(*args):
    return subprocess.check_output(["gh", *args], text=True)


def inventory():
    release_id = gh("api", f"repos/{REPO}/releases/tags/{TAG}", "--jq", ".id").strip()
    data = gh("api", "--paginate", f"repos/{REPO}/releases/{release_id}/assets?per_page=100",
              "--jq", ".[] | [.name, .digest, .uploader.login] | @tsv")
    items = {}
    for line in data.splitlines():
        name, checksum, user = line.split("\t")
        if user == BOT and re.fullmatch(r"sha256:[a-f0-9]{64}",checksum):
            items[name] = checksum[7:]
    return items


def download(name, expected, destination):
    url = f"https://github.com/{REPO}/releases/download/{TAG}/{name}"
    subprocess.run(["curl","-fsSL","--retry","4","--retry-all-errors","-o",destination,url],check=True)
    if digest(destination) != expected:
        raise ValueError("GitHub asset digest mismatch for "+name)


class Checkpoints:
    def __init__(self, lane, objects):
        self.lane = lane
        self.objects = objects
        self.number = 0
        self.inspected = set()
        self.run = os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"]

    def report_failures(self, failures):
        with TemporaryDirectory() as tmp:
            report = Path(tmp)/(f"{self.lane}-{self.run}-errors.txt")
            report.write_text("\n\n".join(failures.values()))
            subprocess.run(["gh","release","upload",TAG,str(report),"--repo",REPO,"--clobber"],check=True)

    def restore(self, required, current_only=frozenset(), expected_imports=None):
        done = set()
        assets = inventory()
        indexes = sorted((name for name in assets if name.endswith((INDEX,PREVIOUS,LEGACY)) and name not in self.inspected),
                         key=lambda n: (not n.endswith(INDEX),not n.startswith(self.lane+"-"),n))
        with TemporaryDirectory() as temp:
            temp = Path(temp)
            for name in indexes:
                extension = next(ext for ext in (INDEX,PREVIOUS,LEGACY) if name.endswith(ext))
                bundle = name.removesuffix(extension)+".zip"
                if bundle not in assets:
                    continue
                index = temp/"index.json"
                download(name,assets[name],index)
                manifest = json.loads(index.read_bytes())
                if manifest["source"]!=SOURCE_SHA or manifest["sha256"]!=assets[bundle]:
                    raise ValueError("Unmatched checkpoint "+name)
                wanted = (set(manifest["modules"]) & required) - done
                if extension==LEGACY:
                    wanted -= current_only
                if not wanted:
                    self.inspected.add(name)
                    continue
                archive = temp/"modules.zip"
                download(bundle, assets[bundle], archive)
                with zipfile.ZipFile(archive) as z:
                    for m in sorted(wanted):
                        if not MODULE.fullmatch(m):
                            raise ValueError("Invalid module name")
                        variant = self.objects/"checked-source"/Path(*m.split(".")).with_suffix(".lean")
                        member = variant.relative_to(self.objects).as_posix()
                        if expected_imports is not None and m in expected_imports:
                            if member not in z.NameToInfo:
                                continue
                            imports = {p.decode() for p in IMP.findall(z.read(member))}
                            if imports != expected_imports[m]:
                                continue
                        for f in files(self.objects,m):
                            f.parent.mkdir(parents=True,exist_ok=True)
                            with z.open(f.relative_to(self.objects).as_posix()) as src, f.open("wb") as dst:
                                head = src.read(5)
                                if head!=b"olean":
                                    raise ValueError("Incomplete object for "+m)
                                dst.write(head)
                                shutil.copyfileobj(src,dst)
                        if member in z.NameToInfo:
                            variant.parent.mkdir(parents=True,exist_ok=True)
                            with z.open(member) as source,variant.open("wb") as dst:
                                shutil.copyfileobj(source,dst)
                        done.add(m)
                archive.unlink()
                self.inspected.add(name)
        print(f"Restored {len(done)}/{len(required)} required modules from GitHub",flush=True)
        return done

    def publish(self, modules):
        if not modules:
            return
        self.number += 1
        stem = f"{self.lane}-{self.run}-{self.number:04}"
        with TemporaryDirectory() as temp:
            temp = Path(temp)
            archive = temp/(stem+".zip")
            with zipfile.ZipFile(archive,"w",zipfile.ZIP_DEFLATED,compresslevel=2) as z:
                for m in modules:
                    for f in files(self.objects,m):
                        z.write(f, f.relative_to(self.objects).as_posix())
                    variant = self.objects/"checked-source"/Path(*m.split(".")).with_suffix(".lean")
                    if variant.is_file():
                        z.write(variant,variant.relative_to(self.objects).as_posix())
            if archive.stat().st_size >= 1900*1024**2:
                if len(modules)==1:
                    raise ValueError("A single module exceeds the release asset limit")
                mid = len(modules)//2
                self.publish(modules[:mid])
                self.publish(modules[mid:])
                return
            # Legacy workers cannot restore a module together with its new page imports.
            index = temp/(stem+INDEX)
            index.write_text(json.dumps({"source":SOURCE_SHA,"sha256":digest(archive),
                                         "commit":os.environ["GITHUB_SHA"],"modules":modules}))
            # The index appears only after all bytes of its matching bundle are published.
            for f in (archive,index):
                subprocess.run(["gh","release","upload",TAG,str(f),"--repo",REPO],check=True)
            print(f"Saved {len(modules)} checked modules ({archive.stat().st_size//1048576} MiB) in {stem}",flush=True)
