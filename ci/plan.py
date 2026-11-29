"""Identify as-yet-unaudited case groups at the pinned source digest."""
import json
import os
from pathlib import Path
import subprocess
import sys

from checkpoints import inventory
from pages import CAPACITY_PARTS, RECHECKS
from source import BASE, CASES, REPO, SOURCE_SHA, TAG, digest

if os.environ["GITHUB_REPOSITORY"]!=REPO:
    raise SystemExit("Unexpected proof repository")
if digest(Path("proof-source.zip"))!=SOURCE_SHA:
    raise SystemExit("Unexpected proof source archive")
if sys.argv[1]=="prepare":
    view = subprocess.run(["gh","release","view",TAG,"--repo",REPO,"--json","tagName"],
                          capture_output=True,text=True)
    if view.returncode:
        if "not found" not in (view.stdout+view.stderr).lower():
            raise SystemExit(view.stderr)
        subprocess.run(["gh","release","create",TAG,"--repo",REPO,"--target",os.environ["GITHUB_SHA"],
                        "--prerelease","--latest=false","--title","Lean 4.33.1 verification checkpoints",
                        "--notes","Compiled modules and axiom audits from the public GitHub Actions replay. "
                                  "The final minimum is established when minimum-audited.txt is present."],check=True)
assets = inventory()
pending = [lane for lane in [*CASES,*BASE] if lane+"-audited.txt" not in assets]
ref = os.environ.get("GITHUB_REF_NAME","main")
if ref.startswith("case/"):
    requested = ref.removeprefix("case/")
    if requested == "repair-capacity-parts":
        pending = [lane for lane in CAPACITY_PARTS if lane+"-audited.txt" not in assets]
    elif requested in [*CASES,*BASE,*RECHECKS]:
        pending = [requested] if requested+"-audited.txt" not in assets else []
    else:
        raise ValueError("Unknown proof case branch")
print("Groups awaiting a hosted axiom audit:",pending,flush=True)
with open(os.environ["GITHUB_OUTPUT"],"a") as out:
    out.write("pending="+json.dumps(pending,separators=(",",":"))+"\n")
    out.write("final="+str("minimum-audited.txt" in assets).lower()+"\n")
