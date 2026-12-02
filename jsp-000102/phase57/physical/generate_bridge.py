"""Generate physical filters and their exact ordered lists. No SAT package is used."""
from pathlib import Path
import json
from itertools import combinations

here = Path(__file__).resolve().parent
spins = here.parent / "spins"
cfg = json.loads((spins / "small.json").read_text())["settings"]
switches = [1,15,35,65,66,68,71,74,76,79,101,102,1027,1093,1094]
sw = set(switches)

def square(x,i,j):
    return (8*x+i,8*x+j,8*(x^(1<<i))+j,8*(x^(1<<j))+i)

author_faces = [square(x,i,j) for x in range(256) for i,j in combinations(range(8),2)
                if not (x & ((1<<i)|(1<<j)))]
lean_faces = [square(x,i,j) for i in range(8) for j in range(i) for x in range(256)
              if not (x & ((1<<i)|(1<<j)))]
def canon(f):
    a,b,c,d = f
    return (b,a,d,c)
assert set(lean_faces) == {canon(f) for f in author_faces}
def lean_list(ls):
    def write(x):
        if isinstance(x,tuple):
            return '('+','.join(map(str,x))+')'
        return str(x)
    return '['+','.join(map(write,ls))+']'
def named_faces(key):
    chosen = {canon(author_faces[i]) for i in cfg[key]}
    return [f for f in lean_faces if f in chosen]

groups = {"labelOpp": named_faces("ou"), "labelNoFull": named_faces("no_full"),
          "labelParity": named_faces("parity"), "labelVertices": sorted(cfg["qu"])}
def generate():
    out = ["import Geometry401", "", "namespace Physical57.Row401","open Wedge56 Target56",
           "set_option maxRecDepth 100000","set_option maxHeartbeats 8000000",""]
    defs = {"keptOpps": "meeting.filter labelOpp.contains",
            "keptFree": "faces.filter labelNoFull.contains",
            "keptParity": "faces.filter labelParity.contains",
            "keptVertices": "ends.filter labelVertices.contains"}
    for name,vals in groups.items():
        typ = "Nat" if name == "labelVertices" else "Face"
        out.append(f"def {name} : List {typ} := {lean_list(vals)}")
    out += [f"def {n} := {e}" for n,e in defs.items()]
    edges = sorted(switches,key=lambda e:(e%8,e//8))
    dbl = [f for f in lean_faces if len(sw & set(f))>=2]
    vals = {"roles":("(edges.filter t)",lean_list(edges)), "fulls":("doubles",lean_list(dbl)),
            "opps":("keptOpps","labelOpp"),"frees":("keptFree","labelNoFull"),
            "parities":("keptParity","labelParity"),"vs":("keptVertices","labelVertices")}
    out += [f"theorem enum_{n} : {var} = {values} := by decide +kernel" for n,(var,values) in vals.items()]
    out += ["", "end Physical57.Row401",""]
    (here/"Filtered401.lean").write_text("\n".join(out),encoding="utf8")
if __name__ == "__main__":
    generate()

