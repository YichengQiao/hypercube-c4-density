"""Check receipt-to-certificate bindings and print the per-group costs on the recorded host."""
import gzip
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
def read(name):
    return json.loads((ROOT / name).read_bytes())

def main():
    build = read("lean-cold.json")
    for name, data in read("lean-lock.json").items():
        file = ROOT.parent / data["source"]
        assert hashlib.sha256(file.read_bytes()).hexdigest() == data["sha256"] == build["modules"][name]["sha256"]
    result = {"clean_lean": {k: build[k] for k in ("lean", "cpu_s", "wall_s", "peak_single_bytes")}}
    for d,n in ((6,31),(5,153)):
        decisions = read(f"shore/d{d}-decision.json")
        traces = read(f"shore/lean-d{d}.json")
        assert len(decisions["rows"]) == len(traces) == n
        arc = ROOT / f"shore/d{d}-refutations.zip"
        assert hashlib.sha256(arc.read_bytes()).hexdigest() == decisions["archive_sha256"]
        with ZipFile(arc) as proofs:
            assert {f"{i}.gz" for i in range(n)} == set(proofs.namelist())
            for i,(a,b) in enumerate(zip(decisions["rows"],traces)):
                assert a["status"] == "UNSAT" and a["row"] == b["row"] == i and b["distance"] == d
                assert a["cnf"] == b["cnf_sha256"] and a["switches"] == b["word"]
                raw = gzip.decompress(proofs.read(f"{i}.gz"))
                assert hashlib.sha256(raw).hexdigest() == a["proof_sha256"]
                assert len(b["lrat_sha256"]) == 64 and b["bytes_lrat"] > 0
                assert f"Shore61.D{d}Row{i:04}.full_unsat" in b["axioms"]
                assert "Lean.ofReduceBool" in b["axioms"] and "sorryAx" not in b["axioms"]
        result[str(d)] = {"full_lean_rows":n,"discovery_and_c_check":decisions["metrics"],
                          "sequential_lean_subprocess_wall_s":round(sum(r["lean_wall_s"] for r in traces),3)}
    print(json.dumps(result, indent=2))

if __name__ == "__main__":
    main()

