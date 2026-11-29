"""Factor two memory-bound certificates into independently importable Lean proofs."""
import re

from split_checks import BETWEEN, split_checks

CAPACITY = "A327094.CapacityW16H9Group7617e9cf16d3"
REPLAY = "A327094.Replay.CompactNarrow36H9Y4Planar_814cc2c9cf9f"
PAGED = (CAPACITY, REPLAY)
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


def capacity_pages(text):
    head, theorem = text.split("theorem impossible ", 1)
    signature, call = theorem.split("  SelectedRowForms.impossible groups ", 1)
    match = re.fullmatch(r"\(by decide\) (\[[\d, ]+\]) choices0 (\[choices1, choices2\]) "
                         r"\(by decide \+kernel\) idx desc box ww hu rows\s+end " + re.escape(CAPACITY), call.strip())
    if not match:
        raise ValueError("Unrecognized capacity theorem")
    indices, rest = match.groups()
    selected = re.search(r"SelectedRowForms\.select budgets \S+ \[([\d, ]+)\] reason0", head)
    count = len(selected[1].split(","))
    test = f"SelectedRowForms.exhausts {indices} {rest}"
    data = CAPACITY + "Pages.Data"
    end = f"\nend {CAPACITY}\n"
    header = f"\n{SECTION}\nnamespace {CAPACITY}\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n"
    outputs = {data: head +
               f"def hostedTest (k : Nat) := {test} (choices0.domains[k]?.getD [])\n\n"
               f"theorem hostedCount : choices0.domains.length = {count} := by decide +kernel\n" + end}
    pages, units = [], []
    for start in range(0, count, 2):
        part = CAPACITY + f"Pages.Outer{start:03}"
        facts = []
        for i in range(start, min(start + 2, count)):
            name = f"hostedOuter{i}"
            facts.append(f"theorem {name} : Lines.Between hostedTest {i} {i + 1} :=\n"
                         "  Lines.between_of_test (by decide +kernel)\n")
            units.append(name)
        outputs[part] = "module\n" + imports([data]) + header + "\n".join(facts) + end
        pages.append(part)
    checked = (f"private theorem hostedAll : choices0.domains.all ({test}) = true := by\n"
               f"  have each : Lines.Between hostedTest 0 {count} := {join(units)}\n"
               "  apply List.all_eq_true.mpr\n  intro d member\n"
               "  obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp member\n"
               "  simpa [hostedTest, hk] using each k (Nat.zero_le _) (hostedCount ▸ hk)\n\n")
    outputs[CAPACITY] = ("module\n" + imports([data, *pages]) + header + checked + "theorem impossible " +
                         signature + "  SelectedRowForms.impossible groups " +
                         call.replace("(by decide +kernel) idx desc", "hostedAll idx desc"))
    return outputs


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
