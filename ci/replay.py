"""Check Lean modules from source and assemble their audited result across hosted jobs."""
from collections import defaultdict
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys
import time
import zlib

from checkpoints import Checkpoints, files
from pages import CAPACITY, CAPACITY_PARTS, RECHECKS, outer_part, prepare, split_capacity, split_second_placements
from source import EXACT, MINIMUM, PRIORITY, REPO, TAG, Project
from split_checks import split_checks

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
OBJECTS = Path(os.environ.get("RUNNER_TEMP","."))/"a327094-objects"


def lean_env():
    env = os.environ.copy()
    for name in ("GH_TOKEN","GITHUB_TOKEN"):
        env.pop(name,None)
    env["LEAN_PATH"] = str(OBJECTS) + os.pathsep + env.get("LEAN_PATH","")
    return env


def compile_one(project, m, mb, deadline, small_checks=False):
    source = project.path(m)
    with TemporaryDirectory(dir=OBJECTS) as tmp:
        input_root = project.root
        variant = None
        if small_checks:
            original = source.read_text()
            if m.startswith(CAPACITY+"Pages.Outer"):
                reduced = split_second_placements(original,project.path(CAPACITY+"Pages.Data").read_text())
            else:
                reduced = split_capacity(split_checks(original))
            if reduced!=original:
                input_root = Path(tmp)/"source"
                source = input_root/source.relative_to(project.root)
                source.parent.mkdir(parents=True,exist_ok=True)
                source.write_text(reduced)
                variant = source
                print("Checking individual states or placements in "+m,flush=True)
        temporary = files(Path(tmp),m)
        temporary[0].parent.mkdir(parents=True,exist_ok=True)
        cmd = ["lean","-j1","-M",str(mb),"-R",str(input_root),"-o",str(temporary[0]),str(source)]
        start = time.monotonic()
        try:
            res = subprocess.run(cmd,cwd=project.root,env=lean_env(),stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT,timeout=max(1,deadline-start))
        except subprocess.TimeoutExpired:
            return "cutoff",""
        log = res.stdout.decode(errors="replace")
        if res.returncode:
            low = log.lower()
            if res.returncode in (-9,137) or any(x in low for x in ("memory_exception","excessive memory","out of memory","std::bad_alloc")):
                return "memory",log[-2500:]
            return "error",log[-6000:]
        for path in temporary:
            with path.open("rb") as f:
                if f.read(5)!=b"olean":
                    raise ValueError("Incomplete compiler output for "+m)
        for new,dest in zip(temporary,files(OBJECTS,m),strict=True):
            dest.parent.mkdir(parents=True,exist_ok=True)
            os.replace(new,dest)
        if variant is not None or m in project.generated:
            destination = OBJECTS/"checked-source"/source.relative_to(input_root)
            destination.parent.mkdir(parents=True,exist_ok=True)
            destination.write_bytes(source.read_bytes())
        elapsed = time.monotonic()-start
        if elapsed>=60:
            print(f"Checked {m} in {elapsed:.0f} s",flush=True)
        return "ok",""


def reservation(project,m):
    if m.startswith(CAPACITY+"Pages.Outer"):
        return 6200
    n = project.sizes[m]
    if n>85000:
        return 9600
    if n>28000:
        return 5400
    return 3600


def audit(project, lane, roots):
    if lane=="final":
        source = (project.root/"AuditMinimum.lean").read_text()
        expected = {"A327094.full_minimum","A327094.eleventhTerm_eq_37"}
    else:
        if lane in CAPACITY_PARTS:
            expected = {CAPACITY+"."+name for m in roots
                        for name in re.findall(r"(?m)^theorem (hostedOuter\d+) :",project.path(m).read_text())}
        elif lane in RECHECKS:
            expected = set(RECHECKS[lane][1])
        else:
            expected = {m+".excluded" for m in roots if re.search(r"36H\d",m)}
        source = "module\n" + "".join("import "+m+"\n" for m in roots)
        source += "".join(f"#check {d}\n#print axioms {d}\n" for d in sorted(expected))
    run = subprocess.run(["lean","-j1","--stdin"],input=source,text=True,env=lean_env(),
                         cwd=project.root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(run.stdout,flush=True)
    run.check_returncode()
    found = {}
    for name,values in re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]",run.stdout):
        found[name] = {a.strip() for a in values.split(",") if a.strip()}
    for name in re.findall(r"'([\w.]+)' does not depend on any axioms",run.stdout):
        found[name] = set()
    if not expected or set(found)!=expected or any(values-ALLOWED for values in found.values()):
        raise ValueError("Unexpected declaration or axiom in the Lean audit")
    return run.stdout


def closed_modules(modules, parents, children):
    """Rebuild any cached descendant whose current page dependencies are unavailable."""
    todo = [m for m in modules if not parents[m] <= modules]
    while todo:
        m = todo.pop()
        if m in modules:
            modules.remove(m)
            todo.extend(children[m])
    return modules


def run(project, lane, minutes):
    project.generated = prepare(project)
    roots = project.roots(lane)
    required = project.closure(roots)
    OBJECTS.mkdir(parents=True,exist_ok=True)
    checkpoints = Checkpoints(lane,OBJECTS)
    parents = {m:project.parents(m) for m in required}
    children = defaultdict(list)
    for m in required:
        for p in parents[m]:
            children[p].append(m)
    current_only = set()
    todo = list(project.generated & required)
    while todo:
        m = todo.pop()
        if m not in current_only:
            current_only.add(m)
            todo.extend(children[m])
    expected_imports = {m:parents[m] for m in project.generated & required}
    done = closed_modules(checkpoints.restore(required,current_only,expected_imports),parents,children)
    if lane=="final":
        missing_inputs = required-done-{MINIMUM,EXACT}
        if missing_inputs:
            raise ValueError(f"Missing {len(missing_inputs)} previously checked inputs: {sorted(missing_inputs)[:8]}")
    # Give a large geometrical subproof an early turn to measure whether it fits.
    priority = PRIORITY.get(lane,"")
    if priority and priority not in required:
        raise ValueError("The priority module is outside this case")
    hard = priority or max(required,key=lambda m:(project.sizes[m],m))
    early = project.closure([hard])
    lane_order = {m:zlib.crc32((lane+"/"+m).encode()) for m in required}
    ready = {m for m in required-done if parents[m]<=done}
    queued = []
    retried = set()
    active = {}
    fresh = []
    initial = len(done)
    locally_checked = 0
    start = last_saved = last_log = time.monotonic()
    exchange_seconds = (4 if lane=="repair-capacity" or lane in CAPACITY_PARTS else 18)*60
    next_exchange = start + exchange_seconds
    cutoff = start+60*minutes
    deadline = cutoff+12*60
    failures = {}
    print(f"{lane} needs {len(required)} modules; large input {hard} has {project.sizes[hard]:,} bytes",flush=True)
    with ThreadPoolExecutor(3) as pool:
        while active or ready or queued:
            now = time.monotonic()
            stop = bool(failures) and (lane in RECHECKS or lane in CAPACITY_PARTS or lane=="final")
            if now >= next_exchange and not active and now < cutoff and not stop:
                checkpoints.publish(fresh)
                fresh = []
                received = checkpoints.restore(required-done,current_only,expected_imports)
                received = closed_modules(done|received,parents,children)-done
                done.update(received)
                for m in received:
                    failures.pop(m,None)
                queued = [m for m in queued if m not in done]
                ready = {m for m in required-done-set(queued)-failures.keys() if parents[m]<=done}
                last_saved = time.monotonic()
                next_exchange = last_saved + exchange_seconds
                if received:
                    print(f"{lane} reused {len(received)} newly checked modules from the other hosted jobs",flush=True)
            if now < cutoff and now < next_exchange and not stop:
                if queued and not active:
                    m = queued.pop(0)
                    active[pool.submit(compile_one,project,m,13000,deadline,True)] = (m,13000)
                    retried.add(m)
                if not queued:
                    budget = 13200-sum(size for _,size in active.values())
                    for m in sorted(ready,key=lambda m:(m not in early,lane=="repair-capacity" and outer_part(m)!=0,-len(children[m]),
                                                       project.sizes[m]//8192,lane_order[m],m)):
                        size = 13000 if m==priority else reservation(project,m)
                        if len(active)>=3 or budget<3600:
                            break
                        if size>budget:
                            continue
                        active[pool.submit(compile_one,project,m,size,deadline,m==priority)] = (m,size)
                        if m==priority:
                            retried.add(m)
                        ready.remove(m)
                        budget -= size
            if not active:
                break
            completed,_ = wait(active,timeout=12,return_when=FIRST_COMPLETED)
            for f in completed:
                m,_ = active.pop(f)
                status,log = f.result()
                if status=="ok":
                    done.add(m)
                    fresh.append(m)
                    locally_checked += 1
                    for child in children[m]:
                        if child not in done and child not in failures and parents[child]<=done:
                            ready.add(child)
                elif status=="memory" and m not in retried:
                    print(f"{m} will retry alone with 13 GB",flush=True)
                    queued.append(m)
                elif status!="cutoff":
                    failures[m] = f"{m} ({status}): {log}"
                    print(failures[m],flush=True)
                    checkpoints.publish(fresh)
                    fresh = []
                    last_saved = time.monotonic()
                    checkpoints.report_failures(failures)
            now = time.monotonic()
            if fresh and (len(fresh)>=400 or priority in fresh or now-last_saved>=25*60):
                checkpoints.publish(fresh)
                fresh = []
                last_saved = now
            if now-last_log>=60:
                print(f"{lane}: {len(done)}/{len(required)} checked after {(now-start)/60:.1f} min; "
                      f"active: {', '.join(m for m,_ in active.values())}",flush=True)
                last_log=now
    checkpoints.publish(fresh)
    if failures:
        raise RuntimeError("\n".join(failures.values()))
    complete = len(done)==len(required)
    transcript = audit(project,lane,roots) if complete else ""
    if not complete and len(done)==initial:
        raise RuntimeError("This interval produced no additional checked modules")
    with open(os.environ["GITHUB_STEP_SUMMARY"],"a") as f:
        f.write(f"### {lane}\n\n{len(done):,} of {len(required):,} required project modules checked. "
                f"This job compiled and checked {locally_checked:,} new modules.\n")
        if transcript:
            f.write("\n```text\n"+transcript+"\n```\n")
    if complete:
        marker = Path(os.environ["RUNNER_TEMP"])/(("minimum" if lane=="final" else lane)+"-audited.txt")
        marker.write_text(transcript)
        # Once published for this exact source version the same result is reusable.
        subprocess.run(["gh","release","upload",TAG,str(marker),"--repo",REPO,"--clobber"],check=True)
    if not complete:
        print(f"Saved progress for the next hosted interval; {len(required)-len(done)} modules remain",flush=True)
    else:
        print(f"Lean audit passed for {lane}",flush=True)


if __name__=="__main__":
    run(Project(Path.cwd()),sys.argv[1],int(sys.argv[2]))
