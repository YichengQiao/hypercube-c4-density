"""Generate the Lean adjacency table from the byte-pinned public edge list."""
from hashlib import sha256
import json
from pathlib import Path
import sys

folder = Path(__file__).resolve().parent
raw = (folder.parent / "verification/q8_odd_square_682.json").read_bytes()
if sha256(raw).hexdigest() != "edb710f7fb007d703cf6154966ffd2b615907097433945ebfa8701fa1239e70d":
    raise ValueError("682-edge input hash changed")
adj = [[] for _ in range(256)]
for u, v in json.loads(raw)["edges"]:
    adj[u].append(v)
    adj[v].append(u)
lines = ["import Std", "", "namespace Q8Certificate", "",
         "/-- Row u lists the neighbours of vertex u. Bit zero is the low bit. -/",
         "def witnessTable : Array (List (Fin 256)) := #["]
lines += ["  [" + ", ".join(map(str, sorted(row))) + "]" + ("," if i < 255 else "")
          for i, row in enumerate(adj)]
lines += ["]", "", "end Q8Certificate", ""]
data = "\n".join(lines).encode("utf-8")
target = folder / "WitnessData.lean"
if "--check" in sys.argv:
    if target.read_bytes() != data:
        raise ValueError("generated adjacency table differs from the supplied Lean source")
    print("Pinned JSON and Lean table agree.")
else:
    target.write_bytes(data)
