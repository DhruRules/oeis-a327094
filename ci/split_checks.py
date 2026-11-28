"""Reduce closed interval checks one state at a time, retaining each original theorem."""
import re

BETWEEN = re.compile(
    r"(?m)^theorem (\w+) : (?:Lines\.)?Between (\w+) (\d+) (\d+) :=\s*"
    r"(?:Lines\.)?between_of_test \(by decide \+kernel\)$")
LIST = re.compile(
    r"(?m)^theorem (\w+) : \(List\.range' (\d+) (\d+)\)\.all (\w+) = true := by decide \+kernel$")


def split_checks(text):
    def proof(label, test, lo, hi, as_list):
        if hi-lo<=1:
            return None
        if hi-lo>4096:
            raise ValueError("Unexpected interval length")
        root = "cloudUnit_"+label+"_"
        parts = [
            f"private theorem {root}{i} : A327094.Lines.Between {test} {i} {i+1} :=\n"
            "  A327094.Lines.between_of_test (by decide +kernel)"
            for i in range(lo,hi)
        ]
        def join(a,b):
            if b==a+1:
                return root+str(a)
            m=(a+b)//2
            return (f"(A327094.Lines.Between.append (f:={test}) (a:={a}) (b:={m}) (c:={b}) "
                    f"{join(a,m)} {join(m,b)})")
        joined = join(lo,hi)
        if as_list:
            parts.append(f"theorem {label} : (List.range' {lo} {hi-lo}).all {test} = true := by\n"
                         f"  have each : A327094.Lines.Between {test} {lo} {hi} := {joined}\n"
                         "  apply List.all_eq_true.mpr\n  intro i mem\n"
                         "  obtain ⟨j, hj, same⟩ := List.mem_range'.mp mem\n"
                         "  simp only [Nat.one_mul] at same\n"
                         "  exact each i (by omega) (by omega)")
        else:
            parts.append(f"theorem {label} : A327094.Lines.Between {test} {lo} {hi} :=\n  {joined}")
        return "\n\n".join(parts)
    def interval(m):
        label,test,lo,hi=m.groups()
        return proof(label,test,int(lo),int(hi),False) or m[0]
    def ranged_list(m):
        label,lo,count,test=m.groups()
        return proof(label,test,int(lo),int(lo)+int(count),True) or m[0]
    return LIST.sub(ranged_list,BETWEEN.sub(interval,text))
