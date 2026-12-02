"""Generate the physical direction-parity routing proof for the 714 new adjacent charts."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ADJ = HERE.parent / "adjacent"

def render():
    raw = gzip.decompress((ADJ / "g9-16-k4-r.txt.gz").read_bytes())
    chart = json.loads((ADJ / "counts.json").read_bytes())
    assert hashlib.sha256(raw).hexdigest() == chart["raw_sha"]
    rows = [tuple(map(int, r.split())) for r in raw.splitlines()]
    indices = chart["all_new_ids"]
    admitted = set(chart["A_parity_ids_among_new"])
    assert len(set(indices)) == len(indices) == 714 and len(admitted) == 148
    assert set(indices) >= admitted
    out = ["import Batch", "namespace Adjacent59", "open Q8Batch",
           "set_option maxRecDepth 60000", "set_option maxHeartbeats 5000000"]
    blocks = []
    for offset in range(0, len(indices), 12):
        name = f"b{offset // 12:02}"
        blocks.append(name)
        source = []
        target = []
        for i in indices[offset:offset+12]:
            word = rows[i]
            assert len(set(word)) == len(word) == 15 and all(0 <= e < 2048 for e in word)
            packed = str(sum(e << (11*j) for j, e in enumerate(word)))
            source.append(packed)
            if i in admitted:
                target.append(packed)
        out += [f"def {name} : List Nat := [" + ", ".join(source) + "]",
                f"def {name}pass : List Nat := [" + ", ".join(target) + "]",
                f"theorem {name}valid : {name}.all validRow = true := by decide +kernel",
                f"theorem {name}filter : {name}.filter admitted = {name}pass := by decide +kernel"]
    out += ["def ledger := " + " ++ ".join(blocks),
            "def support := " + " ++ ".join(b+"pass" for b in blocks),
            "theorem valid : ledger.all validRow = true := by",
            "  simp only [ledger, List.all_append, Bool.and_true, " + ", ".join(b+"valid" for b in blocks) + "]",
            "theorem filtered : ledger.filter admitted = support := by",
            "  simp only [ledger, support, List.filter_append, " + ", ".join(b+"filter" for b in blocks) + "]",
            "theorem counts : (ledger.length,support.length) = (714,148) := by decide +kernel",
            "theorem routes (w : Nat) (hw : w ∈ ledger) (g : Q8PlaneParity.Graph)",
            "    (hm : Q8ProfileCertificate.FamilyMatch (toggle (unpack 15 w)) g)",
            "    (ha : Q8PlaneParity.isA g) : w ∈ support := by",
            "  have adm : admitted w = true := by",
            "    cases h : admitted w with",
            "    | true => rfl",
            "    | false => exact False.elim (member_excludes ledger valid w hw h g hm ha)",
            "  rw [← filtered]",
            "  exact List.mem_filter.mpr ⟨hw,adm⟩",
            "#print axioms valid", "#print axioms filtered", "#print axioms counts",
            "#print axioms routes", "end Adjacent59", ""]
    return "\n".join(out)

if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--write", action="store_true")
    args = ap.parse_args()
    output = HERE / "AdjacentRouting.lean"
    if args.write:
        output.write_bytes(render().encode())
    else:
        assert output.read_text(encoding="utf-8") == render()

