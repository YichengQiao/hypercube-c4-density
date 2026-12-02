"""Generate fixed-board Lean disclosures, their 88 verification cases and the public coverage theorem."""
import argparse
from pathlib import Path
from verify import HERE, read_seed, physical_faces, read_tables, verify


def emit(record):
    tables=read_tables(False)
    verify(tables)
    old,facets=read_seed()
    squares=physical_faces()
    all_edges=set().union(*squares.values())
    src=["import BatchCore","namespace ShoreBatch57","open Shore57","set_option maxRecDepth 200000"]
    names=[]
    for idx,(s,z,pack) in enumerate(tables):
        k=0
        used=set()
        for x,i,j in pack:
            q=squares[x,i,j]
            used.update(q)
            k |= 1 << (8*(8*(x+128*(1-s))+i)+j)
        blocked={e for e in facets[s] if set(e)<=old|{z}}
        loose=0
        for x,y in all_edges-used-blocked:
            loose |= 1 << (8*(x+128*(1-s))+(x^y).bit_length()-1)
        name=f"c{idx:02d}"
        src.append(f"def {name} : Chart := ⟨{str(bool(s)).lower()}, {z}, {hex(k)}, {hex(loose)}⟩")
        names.append(name)
    src.extend(["def boards : List Chart := ["+",".join(names)+"]",
                "def oldPoint (x : Nat) : Bool := (x != 39) && seed (8*x+7)",
                "def permitted : List (Bool × Nat) := [false,true].flatMap fun s =>",
                "  ((List.range 128).filter (fun x => !(oldPoint x))).map fun x => (s,x)",
                "theorem coverage : boards.map (fun c => (c.side,c.point)) = permitted := by decide +kernel",
                "end ShoreBatch57",""])
    files={"BatchData.lean":"\n".join(src)}
    for group in range(11):
        module=f"BatchCheck{group:02d}"
        source=["import BatchData","namespace ShoreBatch57","set_option maxRecDepth 200000","set_option maxHeartbeats 80000000"]
        for name in names[8*group:8*(group+1)]:
            source.append(f"theorem ok_{name} : valid {name}=true := by decide +kernel")
        files[module+".lean"]="\n".join(source+["end ShoreBatch57",""])
    last=["import BatchBase"]+[f"import BatchCheck{i:02d}" for i in range(11)]
    last+=["namespace ShoreBatch57","open Wedge56","set_option maxRecDepth 200000",
            "theorem all_valid : boards.all valid = true := by",
            "  simp only [boards,List.all_cons,List.all_nil,"+",".join("ok_"+n for n in names)+",Bool.and_self]",
            "theorem all_upper (s : Bool) (x : Nat) (hx : x<128) (ho : oldPoint x=false)",
            "    (g : Graph) (ha : Agrees s x g) (hf : ∀ q ∈ faces, full g q=0) : countEdges g≤682 :=",
            "  from_tables all_valid s x hx ho g ha hf",
            "#print axioms all_upper","end ShoreBatch57",""]
    files["BatchComplete.lean"]="\n".join(last)
    for name,body in files.items():
        if record:
            (HERE/name).write_text(body,encoding="utf8")
        else:
            assert (HERE/name).read_text(encoding="utf8")==body,name


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--write",action="store_true")
    emit(p.parse_args().write)
