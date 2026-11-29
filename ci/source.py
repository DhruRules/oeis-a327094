"""Check the published source and map the unrestricted theorem to its CI targets."""
from pathlib import Path, PurePosixPath
import hashlib
import re
import zipfile

from pages import CAPACITY, CAPACITY_PARTS, RECHECKS, outer_part

SOURCE_SHA = "8b79556ba433bd363f9e28196625cc52aed076174cd34954a362c9916a7f2a52"
REPO = "DhruRules/oeis-a327094"
TAG = "lean-4.33.1-" + SOURCE_SHA[:12]
EXACT = "A327094.ExactValue"
MINIMUM = "A327094.MinimumEleven"
CASES = {
    "h8-row3": "A327094.Run36H8Y2Routed",
    "h8-row4": "A327094.Run36H8Y3Routed",
    "h9-row4": "A327094.Run36H9Y3Regional",
    "h9-row5": "A327094.UnifiedProfiles36H9Y4",
    "h10-row5": "A327094.Run36H10Y4Narrow",
}
BASE = ["base-h7", "base-h8-9", "base-h10", "base-h11", "base-h12-13"]
PRIORITY = {"h9-row5": "A327094.CapacityW16H9Group073806c447bd",
            "repair-capacity": CAPACITY + "Pages.Outer000"}
IMP = re.compile(rb"^(?:public )?(?:meta )?import (A327094(?:\.\w+)*)\s*$", re.M)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unpack(archive, dest):
    if digest(archive) != SOURCE_SHA:
        raise ValueError("The source archive differs from the published candidate")
    with zipfile.ZipFile(archive) as src:
        for m in src.infolist():
            p = PurePosixPath(m.filename)
            if p.is_absolute() or ".." in p.parts or "\\" in m.filename:
                raise ValueError(m.filename)
        src.extractall(dest)


class Project:
    def __init__(self, root):
        self.root = root.resolve()
        self.deps = {}
        self.sizes = {}

    def path(self, name):
        return self.root.joinpath(*name.split(".")).with_suffix(".lean")

    def parents(self, name):
        if name not in self.deps:
            body = self.path(name).read_bytes()
            self.deps[name] = {d.decode() for d in IMP.findall(body)}
            self.sizes[name] = len(body)
        return self.deps[name]

    def roots(self, lane):
        if lane in CAPACITY_PARTS:
            part = CAPACITY_PARTS.index(lane)+1
            return sorted(m for m in self.generated if outer_part(m)==part)
        if lane in RECHECKS:
            return [RECHECKS[lane][0]]
        original = self.parents(MINIMUM)
        if not set(CASES.values()) <= original or len(original) != 27:
            raise ValueError("Expected all 26 case exclusions and the assembly theorem")
        if lane in CASES:
            return [CASES[lane]]
        if lane == "final":
            return [EXACT]
        if lane not in BASE:
            raise ValueError(lane)
        by_height = {7: BASE[0], 8: BASE[1], 9: BASE[1], 10: BASE[2],
                     11: BASE[3], 12: BASE[4], 13: BASE[4]}
        remaining = original - set(CASES.values()) - {"A327094.RowCaseAssembly"}
        result = [m for m in sorted(remaining) if by_height[int(re.search(r"36H(\d+)",m)[1])] == lane]
        if len(remaining) != 21 or not result:
            raise ValueError("Invalid previously checked case inventory")
        if lane == BASE[0]:
            result.extend(["A327094.RowCaseAssembly", "A327094.EleventhTerm"])
        return result

    def closure(self, roots):
        found = set()
        todo = list(roots)
        while todo:
            m = todo.pop()
            if m not in found:
                found.add(m)
                todo.extend(self.parents(m))
        return found


if __name__ == "__main__":
    import sys
    unpack(Path(sys.argv[1]),Path(sys.argv[2]))
