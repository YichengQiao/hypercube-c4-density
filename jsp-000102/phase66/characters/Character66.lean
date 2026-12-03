import Geometry66
namespace Character66
open Geometry66 Transfer63
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000
def lower (i : I) := V.filter (fun x=> !x.testBit i.val)
def base (i : I) (x : Nat) := if x.testBit i.val then flip x i else x
def copies (G : Layers) (x : Nat) (i : I) := (atE G false x i).toNat+(atE G true x i).toNat
def col (G : Layers) (i : I) := tot (lower i) (fun x=>copies G x i)
def holes (H : Nat→Bool) (a : W) (b : Bool) := tot (half a b) (fun x=>(H x).toNat)
def hcount (H : Nat→Bool) :=tot V (fun x=>(H x).toNat)
def sumdeg (G : Layers) (a : W) (x : Nat) := ds a (G false x)+ds a (G true x)
def nonhole (G : Layers) (H : Nat→Bool) (a : W) (x : Nat) := if H x then 0 else sumdeg G a x
def cubic (G : Layers) (a : W) (x : Nat) :=choose3 (ds a (G false x))+choose3 (ds a (G true x))
private theorem lowPerm : ∀a : W, ∀b : Bool, ∀i : I, a.val.testBit i.val=true →
    ((half a b).map (base i)).Perm (lower i) := by native_decide
theorem edgeCount (G : Layers) (H : Nat→Bool) (ok : Legal G H)
    (a : W) (b : Bool) (i : I) (hi : i∈support a) :
    tot (half a b) (fun x=>copies G x i)=col G i := by
  have z:=permTotal _ _ (lowPerm a b i (List.mem_filter.mp hi).2) (fun x=>copies G x i)
  have eq : tot (half a b) (fun x=>copies G x i)=tot (half a b) (fun x=>copies G (base i x) i) := by
    apply congrArg List.sum;apply List.map_congr_left;intro x hx
    cases h:x.testBit i.val with
    |false=>simp [base,h]
    |true=>simp only [base,h,if_true,copies];rw [ok.symm false x (slice a b x hx) i,ok.symm true x (slice a b x hx) i]
  rw [eq]
  simpa only [col,tot,List.map_map,Function.comp_def] using z

private theorem splitH (l : List Nat) (s : Nat→Bool) (f : Nat→Nat) (b : Bool) :
  tot (l.filter (fun x=>s x==b)) f+tot (l.filter (fun x=>s x==(!b))) f=tot l f := by
  induction l with
  |nil=>simp [tot]
  |cons x t ih=>cases hx:s x <;> cases b <;> simp [hx,tot,List.filter_cons] at * <;>omega
theorem both (H : Nat→Bool) (a : W) (b : Bool) : holes H a b+holes H a (!b)=hcount H :=
  splitH V (side a) _ b

private theorem horizontal (G : Layers) (H : Nat→Bool) (ok : Legal G H) (cs : ∀i,col G i=85)
    (a : W) (b : Bool) : tot (half a b) (sumdeg G a)=rank a*85 := by
  have eq : sumdeg G a = fun x=>tot (support a) (copies G x) := by
    funext x;unfold sumdeg;rw [degreeSum,degreeSum,←totalAdd];rfl
  rw [eq,totalSwap]
  have q:=congrArg List.sum (List.map_congr_left (l:=support a) (fun i hi=>(edgeCount G H ok a b i hi).trans (cs i)))
  exact q.trans (totalConst (support a) 85)

private theorem activeOne (G : Layers) (H : Nat→Bool) (ok : Legal G H)
    (a : W) (x : Nat) (hx : x∈V) :
    nonhole G H a x + rank a*(H x).toNat ≤ rank a+tot (support a) (fun i=>(H (flip x i)).toNat) := by
  cases here:H x with
  |true=>simp [nonhole,here]
  |false=>
    have one:=totalLe (support a) (copies G x) (fun i=>1+(H (flip x i)).toNat) (by
      intro i _
      have bad:=ok.vertical x hx i
      cases h1:atE G false x i <;> cases h2:atE G true x i <;> cases h3:H (flip x i) <;> simp_all [copies])
    rw [totalAdd,totalConst] at one
    simp only [nonhole,here,Bool.false_eq_true,if_false,Bool.toNat_false,Nat.mul_zero,Nat.add_zero,sumdeg,
      degreeSum,←totalAdd]
    simpa only [rank,Nat.mul_one,copies,atE] using one
theorem active (G : Layers) (H : Nat→Bool) (ok : Legal G H) (a : W) (b : Bool) (nz:a.val≠0) :
    tot (half a b) (nonhole G H a)+rank a*holes H a b ≤64*rank a+rank a*holes H a (!b) := by
  have z:=totalLe (half a b) _ _ (fun x hx=>activeOne G H ok a x (slice a b x hx))
  rw [totalAdd,totalMul,totalAdd,totalConst,sideSize a b nz,totalSwap] at z
  have eq:=congrArg List.sum (List.map_congr_left (l:=support a) (fun i hi=> by
    have l:=perm1 a b i (fun u=>(H u).toNat)
    have bi:a.val.testBit i.val=true:=(List.mem_filter.mp hi).2
    simpa only [bi,Bool.xor_true] using l))
  change tot (support a) (fun i=>tot (half a b) (fun x=>(H (flip x i)).toNat))=
    tot (support a) (fun _=>holes H a (!b)) at eq
  rw [eq,totalConst] at z
  exact z

private theorem row (d : Fin 8) : 3*d.val≤choose3 d.val+8 ∧ 6*d.val≤choose3 d.val+20 ∧
    10*d.val≤choose3 d.val+40 := by decide +revert +kernel
private theorem cap : ∀a w : W,ds a w<8 := by native_decide
private theorem price (G : Layers) (H : Nat→Bool) (a : W) (x : Nat) (q u : Nat)
    (factor : q=6 ∧ u=20 ∨ q=10 ∧ u=40) :
    q*sumdeg G a x ≤ cubic G a x+16+(2*u-16)*(H x).toNat+(q-3)*nonhole G H a x := by
  have v:=row ⟨_,cap a (G false x)⟩;have w:=row ⟨_,cap a (G true x)⟩
  cases hh:H x <;> rcases factor with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    simp only [nonhole,hh,sumdeg,cubic] <;> dsimp at v w ⊢ <;> omega

theorem characterHigh (G : Layers) (H : Nat→Bool) (ok : Legal G H)
    (cs : ∀i,col G i=85) (h40 : hcount H=40) (a : W) (b : Bool) (nz:a.val≠0) :
    (rank a=6 → 1≤holes H a b) ∧ (rank a=7 → 3≤holes H a b) := by
  let e:=!b
  have q:=active G H ok a e nz
  have h:=both H a e
  have yes : (!e)=b := by simp [e]
  rw [yes,h40] at h
  rw [yes] at q
  have x:=starBound G H ok false a e nz
  have y:=starBound G H ok true a e nz
  have tri : ∀v : W, (rank v=6 → (triples v).length=20) ∧ (rank v=7 → (triples v).length=35) := by native_decide
  have all (m n : Nat) (fac : m=6 ∧ n=20 ∨ m=10 ∧ n=40) :=
    totalLe (half a e) _ _ (fun u _=>price G H a u m n fac)
  have C : tot (half a e) (cubic G a)=tot (half a e) (fun x=>choose3 (ds a (G false x)))+
      tot (half a e) (fun x=>choose3 (ds a (G true x))) :=totalAdd _ _ _
  have bnd (m n : Nat) (fac : m=6 ∧ n=20 ∨ m=10 ∧ n=40) :
      m*(rank a*85) ≤32*(triples a).length+64*16+(2*n-16)*holes H a e+
                        (m-3)*tot (half a e) (nonhole G H a) := by
    have z:=all m n fac
    repeat rw [totalAdd] at z
    repeat rw [totalMul] at z
    rw [totalConst,sideSize a e nz,horizontal G H ok cs,C] at z
    change _≤ _ + _ + (2*n-16)*holes H a e + _ at z
    omega
  constructor
  · intro r;have z:=bnd 6 20 (Or.inl ⟨rfl,rfl⟩);rw [r,(tri a).1 r] at z;rw [r] at q;omega
  · intro r;have z:=bnd 10 40 (Or.inr ⟨rfl,rfl⟩);rw [r,(tri a).2 r] at z;rw [r] at q;omega
#print axioms characterHigh
end Character66
