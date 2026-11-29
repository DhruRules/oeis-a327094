"""Factor two memory-bound certificates into independently importable Lean proofs."""
import re

from split_checks import BETWEEN, split_checks

CAPACITY = "A327094.CapacityW16H9Group7617e9cf16d3"
REPLAY = "A327094.Replay.CompactNarrow36H9Y4Planar_814cc2c9cf9f"
RECHECKS = {
    "repair-capacity": (CAPACITY, [CAPACITY + ".impossible"]),
    "repair-replay": (REPLAY, ["A327094.CompactNarrow36H9Y4Planar0235.impossible",
                              "A327094.CompactNarrow36H9Y4Planar0236.impossible"]),
}
SECTION = "@[expose] public section"
NAMESPACE = re.compile(r"(?ms)^namespace (A327094\.\w+)\n(.*?)^end \1$")


def imports(modules):
    return "".join(f"public import {m}\n" for m in modules)


def join(names):
    if len(names) == 1:
        return names[0]
    mid = len(names) // 2
    return f"(A327094.Lines.Between.append {join(names[:mid])} {join(names[mid:])})"


CAPACITY_NS = re.compile(r"(?m)^namespace (A327094\.CapacityW\d+H\d+Group[0-9a-f]+(?:Vectors)?)$")


def capacity_parts(text, target):
    head, theorem = text.split("theorem impossible ", 1)
    signature, call = theorem.split("  SelectedRowForms.impossible groups ", 1)
    match = re.fullmatch(r"\(by decide\) (\[[\d, ]+\]) choices0 (\[(?:choices\d+(?:, choices\d+)*)?\]) "
                         r"\(by decide \+kernel\) idx desc box ww hu rows\s+end " + re.escape(target), call.strip())
    if not match:
        raise ValueError("Unrecognized capacity theorem")
    indices, rest = match.groups()
    selected = re.search(r"SelectedRowForms\.select budgets \S+ \[([\d, ]+)\] reason0", head)
    count = len(re.findall(r"\d+", selected[1]))
    test = f"SelectedRowForms.exhausts {indices} {rest}"
    header = f"\n{SECTION}\nnamespace {target}\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n"
    data = (head + f"def hostedTest (k : Nat) := {test} (choices0.domains[k]?.getD [])\n\n"
            f"theorem hostedCount : choices0.domains.length = {count} := by decide +kernel\n")
    units = [f"hostedOuter{i}" for i in range(count)]
    facts = [f"theorem {name} : Lines.Between hostedTest {i} {i + 1} :=\n"
             "  Lines.between_of_test (by decide +kernel)\n" for i, name in enumerate(units)]
    checked = (f"private theorem hostedAll : choices0.domains.all ({test}) = true := by\n"
               f"  have each : Lines.Between hostedTest 0 {count} := {join(units)}\n"
               "  apply List.all_eq_true.mpr\n  intro d member\n"
               "  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp member\n"
               "  simpa [hostedTest, hk] using each k (Nat.zero_le _) (hostedCount ▸ hk)\n\n")
    finish = (checked + "theorem impossible " + signature + "  SelectedRowForms.impossible groups " +
              call.replace("(by decide +kernel) idx desc", "hostedAll idx desc"))
    return data, header, facts, finish


def capacity_pages(text):
    data, header, facts, finish = capacity_parts(text, CAPACITY)
    base = CAPACITY + "Pages.Data"
    end = f"\nend {CAPACITY}\n"
    outputs = {base: data + end}
    for start in range(0, len(facts), 2):
        part = CAPACITY + f"Pages.Outer{start:03}"
        outputs[part] = "module\n" + imports([base]) + header + "\n".join(facts[start:start+2]) + end
    outputs[CAPACITY] = "module\n" + imports(outputs) + header + finish
    return outputs


def split_capacity(text):
    ns = CAPACITY_NS.search(text)
    if not ns or "  SelectedRowForms.impossible groups " not in text:
        return text
    data, _, facts, finish = capacity_parts(text, ns[1])
    return data + "\n" + "\n".join("private " + f for f in facts) + "\n" + finish


def split_second_placements(page, data):
    """Prove a single outer placement by covering every choice of the second piece."""
    options = re.search(r"def choices1 : SelectedRowForms.Options (\d+) (\d+) budgets :=\n"
                        r"  SelectedRowForms.select budgets \S+ \[([\d, ]+)\] reason1", data)
    layout = re.search(r"def hostedTest \(k : Nat\) := SelectedRowForms.exhausts (\[[\d, ]+\]) "
                       r"\[choices1(, choices\d+)*\]", data)
    if not options or not layout:
        raise ValueError("Missing the second capacity placement family")
    width, height, ids = options.groups()
    count = len(re.findall(r"\d+", ids))
    indices = layout[1]
    rest = "[" + ", ".join(re.findall(r"choices\d+", layout[0])[1:]) + "]"
    imports_and_options, original = page.split("theorem hostedOuter", 1)
    helper = (
        f"private def hostedPair (i j : Nat) :=\n"
        f"  SelectedRowForms.exhausts (W := {width}) (h := {height}) (r := budgets) {indices} {rest}\n"
        f"    (AlignedRowForms.meet {height} (choices0.domains[i]?.getD []) (choices1.domains[j]?.getD []))\n\n"
        f"private theorem hostedSecondCount : choices1.domains.length = {count} := by decide +kernel\n\n"
        "private theorem hostedList {α : Type} (xs : List α) (fallback : α) (f : α → Bool) {n : Nat}\n"
        "    (length : xs.length = n) (each : Lines.Between (fun k => f (xs[k]?.getD fallback)) 0 n) :\n"
        "    xs.all f = true := by\n"
        "  apply List.all_eq_true.mpr\n  intro a member\n"
        "  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp member\n"
        "  simpa [hk] using each k (Nat.zero_le _) (length ▸ hk)\n\n")
    declaration = re.compile(r"theorem hostedOuter(\d+) : Lines.Between hostedTest (\d+) (\d+) :=\n"
                             r"  Lines.between_of_test \(by decide \+kernel\)")
    def factor(match):
        i, start, end = map(int, match.groups())
        if i != start or end != start+1:
            raise ValueError("Unexpected outer placement interval")
        chunks, names = [], []
        for lo in range(0, count, 4):
            name = f"hostedPair{i}At{lo}"
            chunks.append(f"private theorem {name} : Lines.Between (hostedPair {i}) {lo} {min(lo+4,count)} :=\n"
                          "  Lines.between_of_test (by decide +kernel)")
            names.append(name)
        chunks.append(f"theorem hostedOuter{i} : Lines.Between hostedTest {i} {end} := by\n"
                      f"  have pairs : Lines.Between (hostedPair {i}) 0 {count} := {join(names)}\n"
                      f"  intro k lo hi\n  have eq : k = {i} := by omega\n  subst k\n"
                      "  apply Bool.or_eq_true_iff.mpr\n"
                      "  exact Or.inr (hostedList choices1.domains [] _ hostedSecondCount pairs)")
        return "\n\n".join(chunks)
    converted, hits = declaration.subn(factor, "theorem hostedOuter" + original)
    if not hits:
        raise ValueError("Missing the outer placement checks")
    return imports_and_options + helper + converted


def replay_pages(text):
    preamble, body = text.split(SECTION, 1)
    blocks = list(NAMESPACE.finditer(body))
    if not blocks or NAMESPACE.sub("", body).strip():
        raise ValueError("Unexpected declarations outside replay namespaces")
    outputs, pages, tails = {}, [], []
    for block in blocks:
        namespace, content = block.groups()
        ranges = list(BETWEEN.finditer(content))
        if not ranges or any(content[a.end():b.start()].strip() for a, b in zip(ranges, ranges[1:])):
            raise ValueError("Unexpected replay range layout")
        front = content[:ranges[0].start()]
        options, definitions = front.split("def ", 1)
        if re.search(r"(?m)^private ", front):
            raise ValueError("Private replay data would cross a module boundary")
        tail = content[ranges[-1].end():].strip()
        if not tail.startswith("private theorem checked ") or "theorem impossible " not in tail:
            raise ValueError("Missing replay conclusion")
        header = f"{SECTION}\nnamespace {namespace}\n{options.strip()}\n\n"
        end = f"\nend {namespace}\n"
        prefix = REPLAY + "Pages." + namespace.rsplit(".", 1)[-1]
        data = prefix + ".Data"
        outputs[data] = preamble + header + "def " + definitions.rstrip() + "\n" + end
        pages.append(data)
        for m in ranges:
            part = prefix + "." + m[1].capitalize()
            outputs[part] = "module\n" + imports([data]) + header + split_checks(m[0]) + "\n" + end
            pages.append(part)
        tails.append(f"namespace {namespace}\n{options.strip()}\n\n" + tail + "\n" + end)
    outputs[REPLAY] = "module\n" + imports(pages) + "\n" + SECTION + "\n" + "\n".join(tails)
    return outputs


def prepare(project):
    generated = set()
    for target, make in ((CAPACITY, capacity_pages), (REPLAY, replay_pages)):
        contents = make(project.path(target).read_text())
        for name, source in contents.items():
            path = project.path(name)
            if name != target and path.exists():
                raise ValueError("Generated proof module already exists: " + name)
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(source)
        generated.update(contents)
    return generated
