import Low66
import Full62
namespace Physical66
open Geometry66 Character66 Transfer63
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def ambient (i : I) : Full62.Axis := ⟨i.val,by omega⟩
def lift (x : Nat) (l : Bool) := x+128*l.toNat
def encode (p : I→Bool) : W := ⟨(tot axes (fun i=>if p i then 2^i.val else 0))%128,by omega⟩
private def bits (p q r s t u v : Bool) (i : I) :=[p,q,r,s,t,u,v][i.val]!
private theorem from7 (p q r s t u v : Bool) (i : I) :
    (encode (bits p q r s t u v)).val.testBit i.val=bits p q r s t u v i := by decide +revert +kernel
theorem encoded (f : I→Bool) (i : I) : (encode f).val.testBit i.val=f i := by
  have casesI : ∀j:I,j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 :=by decide +kernel
  have eq : f=bits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) := by
    funext j;rcases casesI j with h|h|h|h|h|h|h <;> subst j <;>rfl
  calc (encode f).val.testBit i.val = (encode (bits (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6))).val.testBit i.val :=congrArg (fun u=>(encode u).val.testBit i.val) eq
       _ = f i :=(from7 _ _ _ _ _ _ _ i).trans (congrFun eq i).symm

def board (g : Full62.Graph) : Layers := fun l x=>encode (fun i=>Full62.on g (lift x l) (ambient i))
def H (g : Full62.Graph) (x : Nat) := !(Full62.on g x 7)
def direction (g : Full62.Graph) (i : Full62.Axis) :=
  tot ((List.range 256).filter (fun x=> !x.testBit i.val)) (fun x=>(Full62.on g x i).toNat)
private theorem get (g : Full62.Graph) (l : Bool) (x : Nat) (i : I) :
    atE (board g) l x i=Full62.on g (lift x l) (ambient i) := encoded _ _
private theorem pos : ∀x : W, ∀l : Bool,∀i j : I,
    lift x.val l<256 ∧ lift (Geometry66.flip x.val i) l=Full62.step (lift x.val l) (ambient i) ∧
    lift (opp x.val i j) l=Full62.step (Full62.step (lift x.val l) (ambient i)) (ambient j) ∧
    lift x.val true=Full62.step x.val 7 ∧ Geometry66.flip x.val i=Full62.step x.val (ambient i) := by native_decide
theorem physical (g : Full62.Graph) (sq : Full62.free g) : Legal (board g) (H g) := by
  constructor
  · intro l x hx i
    have t:=pos ⟨x,vertex x hx⟩ l i i
    rw [get,get,t.2.1,Full62.same]
  · intro l x hx i j ne h
    have t:=pos ⟨x,vertex x hx⟩ l i j
    simp only [get,t.2.2.1] at h
    let y:=lift x l;let p:=ambient i;let q:=ambient j
    have perm:Full62.step (Full62.step y q) p=Full62.step (Full62.step y p) q:=by
      simp only [Full62.step,Nat.xor_assoc];rw [Nat.xor_comm (2^q.val) (2^p.val)]
    have inside:=sq y t.1 p q (fun e=>ne (Fin.ext (congrArg (fun u : Full62.Axis=>u.val) e)))
    apply inside
    refine ⟨h.1,h.2.1,?_,?_⟩
    · exact (Full62.same g (Full62.step y p) q) ▸ h.2.2.2
    · rw [←Full62.same g (Full62.step y q) p,perm];exact h.2.2.1
  · intro x hx i hr
    have t:=pos ⟨x,vertex x hx⟩ false i i
    simp only [get,H,Bool.not_eq_false'] at hr
    have yes:=sq x (by have z:=vertex x hx;omega) (ambient i) 7 (fun e=>(by have q:=congrArg Fin.val e;change i.val=7 at q;omega : False))
    exact yes ⟨by simpa [lift] using hr.1,hr.2.2.1,t.2.2.2.2 ▸ hr.2.2.2,t.2.2.2.1 ▸ hr.2.1⟩

private theorem perm (i : I) :
 (((List.range 256).filter (fun x=> !x.testBit (ambient i).val))).Perm
    (((lower i).map (fun x=>lift x false))++((lower i).map (fun x=>lift x true))) := by native_decide +revert
private theorem ap (xs ys : List α) (f : α→Nat) : tot (xs++ys) f=tot xs f+tot ys f := by
  induction xs with
  |nil=>simp [tot]
  |cons x t ih=>simp [tot] at ih ⊢;omega
private theorem count (g : Full62.Graph) (i : I) : col (board g) i=direction g (ambient i) := by
  unfold direction col Character66.copies;rw [permTotal _ _ (perm i),ap,totalAdd]
  simp only [get,tot,List.map_map,Function.comp_def]
private theorem holes40 (g : Full62.Graph) (count : direction g 7=88) : hcount (H g)=40 :=by
  have dom: ((List.range 256).filter (fun x=> !x.testBit 7))=V :=by decide
  change tot ((List.range 256).filter (fun x=> !x.testBit 7)) _=88 at count
  rw [dom] at count
  have eq:=totalConst V 1
  have split: (fun x=>(H g x).toNat+(Full62.on g x 7).toNat)=(fun _=>1) := by
    funext x;cases h:Full62.on g x 7 <;>simp [H,h]
  rw [←split,totalAdd] at eq
  have n:V.length=128:=by decide
  rw [n] at eq;unfold hcount;omega

/-- Counts at true unit edges, all coordinate squares, no density theorem or atlas as a premise. -/
theorem profileA (g : Full62.Graph) (sq : Full62.free g) (heavy : direction g 7=88)
    (lights : ∀i : I,direction g (ambient i)=85) (a : W) (nz : a.val≠0) (b : Bool) :
    (if rank a≤5 then 5 else if rank a=6 then 1 else 3)≤holes (H g) a b :=
  Low66.allCharacters _ _ (physical g sq) (fun i=>(count g i).trans (lights i)) (holes40 g heavy) a b nz

theorem fullAffineSpan (g : Full62.Graph) (sq : Full62.free g) (heavy : direction g 7=88)
    (lights : ∀i : I,direction g (ambient i)=85) (a : W) (nz : a.val≠0) (b : Bool) :
    ∃x∈V,H g x=true ∧ side a x=b := by
  have p:=profileA g sq heavy lights a nz b
  by_cases found:∃x∈V,H g x=true ∧ side a x=b
  · exact found
  · have eq:tot (half a b) (fun x=>(H g x).toNat)=tot (half a b) (fun _=>0) := by
      apply congrArg List.sum;apply List.map_congr_left;intro x hx
      have h:=List.mem_filter.mp hx
      cases yes:H g x with
      |false=>rfl
      |true=>exact False.elim (found ⟨x,h.1,yes,beq_iff_eq.mp h.2⟩)
    rw [totalConst] at eq
    unfold holes at p
    split at p <;> (try split at p) <;> omega
#print axioms physical
#print axioms profileA
#print axioms fullAffineSpan
end Physical66
