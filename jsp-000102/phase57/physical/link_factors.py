"""Write closed Boolean truth tables connecting a Lean factor to its physical observable.

Addresses are checked in Lean, including the reordering of the two square directions.
Regenerating this file is optional for proof checking.
"""
from pathlib import Path
import re
from generate_bridge import here,spins,author_faces,canon,sw,lean_list

def leaf(i,kind,obj,scope):
    variables={e:f"b{k}" for k,e in enumerate(scope)}
    def bit(e,union=False):
        return "true" if union and e in sw else variables[e]
    def nat(b):
        return f"(({b}).toNat)"
    def cast(n):
        return f"(Int.ofNat ({n}))"
    args=" ".join(variables.values())
    if kind == "role":
        simple=f"(-3:Int) * {cast(nat('!'+bit(obj)))}"
        real=f"(-3:Int) * (missing t g {obj} : Int)"
    elif kind == "high_degree":
        star=[8*(obj&~(1<<j))+j for j in range(8)]
        acc="0"
        for e in reversed(star):
            acc=f"({nat(bit(e,True))} + {acc})"
        simple=f"-{cast('high '+acc)}"
        real=f"-(high (degree (unionG t g) {obj}) : Int)"
    else:
        q=canon(author_faces[obj])
        fs="("+",".join(map(str,q))+")"
        is_union=kind in ("full","opposite")
        a,b,c,d=[bit(e,is_union) for e in q]
        if kind in ("full","c4"):
            simple=cast(nat(f"{a} && {b} && {c} && {d}"))
            real=f"(full {'(unionG t g)' if is_union else 'g'} {fs} : Int)"
            if kind=="c4":
                simple="(-27:Int) * "+simple
                real="(-27:Int) * "+real
        elif kind=="opposite":
            simple="-"+cast(nat(f"({a} && {d} && !({b} || {c})) || ({b} && {c} && !({a} || {d}))"))
            real=f"-(opposite (unionG t g) {fs} : Int)"
        elif kind=="parity":
            tval="true" if len(sw.intersection(q))%2 else "false"
            simple="(-27:Int) * "+cast(nat(f"(xor (xor {a} {b}) (xor {c} {d})) == {tval}"))
            real=f"(-27:Int) * (bad g {fs} : Int)"
        else:
            raise ValueError(kind)
    idx="0"
    for b in reversed(list(variables.values())):
        idx=f"({nat(b)} + 2*{idx})"
    name=f"Spin401.f{i:03}"
    return f"""theorem leaf{i:03} (g : Graph) : eval {name} g = {real} := by
  have h : ∀ {args} : Bool, {name}.values.getD {idx} 0 = {simple} := by decide +kernel
  exact h {' '.join(f'(g {e})' for e in scope)}
"""

def build():
    src=(spins/"SpinInput.lean").read_text(encoding="utf-8-sig")
    rows=re.findall(r"-- (\w+) (\d+)\s+def f(\d+) : Factor := ⟨\[([\d,]*)\]",src)
    assert len(rows)==99
    out=["import Score401","import SpinInput","","namespace Physical57.Row401",
         "open Wedge56 Target56 SpinFactors","set_option maxRecDepth 200000",
         "set_option maxHeartbeats 4000000",""]
    for kind,obj,i,scope in rows:
        out.append(leaf(int(i),kind,int(obj),list(map(int,scope.split(",")))))
    out.append("end Physical57.Row401\n")
    (here/"Leaves401.lean").write_text("\n".join(out),encoding="utf8")
    names=",".join(f"leaf{i:03}" for i in range(99))
    sumproof=f"""import Leaves401

namespace Physical57.Row401
open Wedge56 Target56 SpinFactors
set_option maxRecDepth 200000
set_option maxHeartbeats 7000000

theorem physicalScore (g : Graph) : score Spin401.input g = rawScore g := by
  unfold rawScore
  rw [enum_fulls,enum_roles,enum_opps,enum_frees,enum_parities,enum_vs]
  simp only [score,Spin401.input,total,labelOpp,labelNoFull,labelParity,labelVertices,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.natCast_add,Int.cast_ofNat_Int,
    {names}]
  omega

#print axioms Physical57.Row401.physicalScore
end Physical57.Row401
"""
    (here/"Link401.lean").write_text(sumproof,encoding="utf8")

if __name__=="__main__":
    build()

