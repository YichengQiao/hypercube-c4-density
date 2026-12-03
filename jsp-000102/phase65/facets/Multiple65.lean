import Dense64
import Transfer63

namespace Multiple65
open Transfer63

set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

def vertices := List.range 32
def axes := List.range 5
def lows (i : Nat) := vertices.filter (fun x=> !x.testBit i)
def slots := axes.flatMap (fun i=>(lows i).map (fun x=>(x,i)))
def endpoints (xs : List Slot) := xs.flatMap (fun s=>[s.1,s.1 ^^^ 2^s.2])

private theorem incidences : (endpoints slots).Perm (axes.flatMap (fun _=>vertices)) := by
  decide +kernel

private theorem countEnds (xs : List Slot) (h : Nat → Nat) :
    tot xs (fun s=>h s.1+h (s.1 ^^^ 2^s.2))=tot (endpoints xs) h := by
  unfold endpoints
  rw [flatTotal]
  apply congrArg List.sum
  apply List.map_congr_left
  intro s _
  simp [tot]

/-- Two actual horizontal layers and the 32 vertical edges in a six-cube. -/
theorem upright (bot top : Slot → Bool) (vert : Nat → Bool)
    (sq : ∀s∈slots, ¬ (bot s=true ∧ top s=true ∧ vert s.1=true ∧
                                         vert (s.1 ^^^ 2^s.2)=true)) :
    tot slots (fun s=>(bot s).toNat+(top s).toNat) + tot vertices (fun x=>(vert x).toNat)
      + 4 * tot vertices (fun x=>(vert x).toNat) ≤ 240 := by
  let h := fun x=>(!(vert x)).toNat
  let t := fun x=>(vert x).toNat
  have le := totalLe slots (fun s=>(bot s).toNat+(top s).toNat)
    (fun s=>1+(h s.1+h (s.1 ^^^ 2^s.2))) (by
      intro s hs
      have q:=sq s hs
      simp only [h]
      cases eb : bot s <;> cases et : top s <;> cases ev : vert s.1 <;>
        cases ew : vert (s.1 ^^^ 2^s.2) <;> simp_all)
  rw [totalAdd slots (fun _=>1) (fun s=>h s.1+h (s.1 ^^^ 2^s.2)),totalConst,
      countEnds,permTotal _ _ incidences,flatTotal,totalConst] at le
  have sl : slots.length=80 := by decide
  have ax : axes.length=5 := by decide
  rw [sl,ax] at le
  have part : tot vertices h + tot vertices t=32 := by
    rw [←totalAdd]
    have pt : (fun x=>h x+t x) = (fun _=>1) := by
      funext x
      cases e : vert x <;> simp [h,t,e]
    rw [pt,totalConst]
    decide
  change _ + tot vertices t + 4 * tot vertices t ≤ 240
  omega

def sharedHeavy (r j : Nat) (b : Bool) :=
  ((List.range 64).filter (fun x=>(x.testBit j==b) && (Dense64.word r 6).testBit x)).length

/-- Every labelled shared slice is carried to one of these 240 labelled sides. -/
theorem tabulatedSlices : ∀ r : Fin 20, ∀j : Fin 6, ∀b : Bool,
    16 ≤ sharedHeavy r.val j.val b ∧
    (sharedHeavy r.val j.val b=16 →
      Dense64.faceSize r.val j.val b=128 ∧ Dense64.faceSize r.val j.val (!b)=128) := by
  native_decide

/-- Each 302-facet supplies its own isometry and its own labelled transverse axis.
    The two roots need not use the same isometry or the same chart. -/
theorem excludesPair (r u : Fin 20) (j k : Fin 6) (a b : Bool)
    (s t x y z w : Nat)
    (root₁ : s=sharedHeavy r.val j.val a)
    (root₂ : s=sharedHeavy u.val k.val b)
    (faces₁ : x=Dense64.faceSize r.val j.val a ∧ y=Dense64.faceSize r.val j.val (!a))
    (faces₂ : z=Dense64.faceSize u.val k.val (!b))
    (partition : x+y+z+w=513) (near : 125≤w)
    (diagonal : t+38+38=88+s) (physical : w+4*t≤240) : False := by
  obtain ⟨h1,c1⟩:=tabulatedSlices r j a
  obtain ⟨_,c2⟩:=tabulatedSlices u k b
  have e : s=16 := by omega
  obtain ⟨v1,v2⟩:=c1 (by omega)
  obtain ⟨_,v3⟩:=c2 (by omega)
  omega

#print axioms upright
#print axioms tabulatedSlices
#print axioms excludesPair
end Multiple65
