"""Check the page boundaries and imports against the exact published proof archive."""
from collections import Counter
from pathlib import Path
import re
import unittest
import zipfile

from pages import BATCH, CAPACITY, REPLAY, NAMESPACE, batch_pages, capacity_pages, replay_pages, split_capacity, split_second_placements
from replay import closed_modules
from source import IMP
from split_checks import BETWEEN


class ProofPages(unittest.TestCase):
    def test_base_batch_ranges(self):
        archive = Path(__file__).resolve().parents[1] / "proof-source.zip"
        with zipfile.ZipFile(archive) as z:
            raw = z.read(BATCH.replace(".", "/") + ".lean").decode().replace("\r\n", "\n")
        modules = batch_pages(raw)
        imports = {p.decode() for p in IMP.findall(modules[BATCH].encode())}
        self.assertEqual(imports, modules.keys()-{BATCH})
        covered = []
        for r in BETWEEN.finditer(raw):
            part = modules[BATCH+"Pages."+r[1].capitalize()]
            self.assertIn("theorem "+r[1]+" :", part)
            units = [int(n) for n in re.findall(r"private theorem \w+ : A327094.Lines.Between test (\d+) \d+", part)]
            self.assertEqual(units, list(range(int(r[3]), int(r[4]))))
            covered.extend(units)
        self.assertEqual(covered, list(range(239)))

    def test_old_checkpoint_with_missing_page(self):
        parents = {"table":set(), "page":{"table"}, "batch":{"page"}, "case":{"batch"}, "other":{"table"}}
        children = {p:[m for m in parents if p in parents[m]] for p in parents}
        known = {"table", "batch", "case", "other"}
        self.assertEqual(closed_modules(known,parents,children), {"table","other"})
        self.assertEqual(closed_modules(set(parents),parents,children), set(parents))

    def test_second_placement_coverage(self):
        archive = Path(__file__).resolve().parents[1] / "proof-source.zip"
        with zipfile.ZipFile(archive) as z:
            raw = z.read(CAPACITY.replace(".", "/") + ".lean").decode().replace("\r\n", "\n")
        modules = capacity_pages(raw)
        data = modules[CAPACITY+"Pages.Data"]
        count = len(re.search(r"SelectedRowForms\.select budgets \S+ \[([\d, ]+)\] reason1", data)[1].split(","))
        units = {}
        for name, page in modules.items():
            if not name.startswith(CAPACITY + "Pages.Outer"):
                continue
            nested = split_second_placements(page, data)
            self.assertEqual(IMP.findall(page.encode()), IMP.findall(nested.encode()))
            for i, lo, hi in re.findall(r"private theorem \w+ : Lines.Between \(hostedPair (\d+)\) (\d+) (\d+)", nested):
                units.setdefault(int(i), []).extend(range(int(lo), int(hi)))
        self.assertEqual(sorted(units), list(range(52)))
        for placements in units.values():
            self.assertEqual(placements, list(range(count)))

    def test_capacity_fallback(self):
        archive = Path(__file__).resolve().parents[1] / "proof-source.zip"
        with zipfile.ZipFile(archive) as z:
            for f in z.namelist():
                if not re.fullmatch(r"A327094/CapacityW\d+H\d+Group[0-9a-f]+(?:Vectors)?\.lean", f):
                    continue
                raw = z.read(f).decode().replace("\r\n", "\n")
                checked = split_capacity(raw)
                if "  SelectedRowForms.impossible groups " not in raw:
                    self.assertEqual(raw, checked)
                    continue
                with self.subTest(module=f):
                    first = re.search(r"SelectedRowForms\.select budgets \S+ \[([\d, ]*)\] reason0", raw)
                    count = len(re.findall(r"\d+", first[1]))
                    units = list(map(int, re.findall(r"private theorem hostedOuter(\d+) :", checked)))
                    self.assertEqual(units, list(range(count)))
                    self.assertIn("hostedAll idx desc", checked)
                    self.assertEqual(IMP.findall(raw.encode()), IMP.findall(checked.encode()))

    def test_public_declarations_and_exhaustive_intervals(self):
        archive = Path(__file__).resolve().parents[1] / "proof-source.zip"
        with zipfile.ZipFile(archive) as z:
            members = set(z.namelist())
            for target, generator in [(CAPACITY, capacity_pages), (REPLAY, replay_pages)]:
                raw = z.read(target.replace(".", "/") + ".lean").decode().replace("\r\n", "\n")
                with self.subTest(target=target):
                    modules = generator(raw)
                    reached, todo = set(), [target]
                    while todo:
                        name = todo.pop()
                        if name in reached:
                            continue
                        reached.add(name)
                        for dep in IMP.findall(modules[name].encode()):
                            dep = dep.decode()
                            if dep in modules:
                                todo.append(dep)
                            else:
                                self.assertIn(dep.replace(".", "/") + ".lean", members)
                    self.assertEqual(reached, modules.keys())
                    declarations = r"(?m)^(?:private )?(?:theorem|def) (\w+)"
                    expected = Counter(re.findall(declarations, raw))
                    generated = "\n".join(modules.values())
                    self.assertFalse(expected - Counter(re.findall(declarations, generated)))
                    if target == CAPACITY:
                        items = re.search(r"SelectedRowForms\.select budgets \S+ \[([\d, ]+)\] reason0", raw)
                        count = len(items[1].split(","))
                        first = sorted(map(int, re.findall(r"theorem hostedOuter(\d+) :", generated)))
                        self.assertEqual(first, list(range(count)))
                        self.assertIn("hostedAll idx desc", modules[target])
                        continue
                    for ns, source in NAMESPACE.findall(raw):
                        count = int(re.search(r"private theorem checked : Between test 0 (\d+)", source)[1])
                        units = []
                        for match in BETWEEN.finditer(source):
                            part = target + "Pages." + ns.split(".")[-1] + "." + match[1].capitalize()
                            page = modules[part]
                            lo, hi = int(match[3]), int(match[4])
                            if hi == lo + 1:
                                self.assertIn(match[0], page)
                                units.append(lo)
                            else:
                                pairs = re.findall(r"private theorem \w+ : A327094.Lines.Between test (\d+) (\d+)", page)
                                self.assertEqual([(int(a), int(b)) for a, b in pairs],
                                                 [(i, i+1) for i in range(lo, hi)])
                                units.extend(range(lo, hi))
                        self.assertEqual(sorted(units), list(range(count)))


if __name__ == "__main__":
    unittest.main()
