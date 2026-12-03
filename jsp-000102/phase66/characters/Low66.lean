import Character66
namespace Low66
open Geometry66 Transfer63 Character66
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

private theorem app (xs ys : List α) (f : α→Nat) : tot (xs++ys) f=tot xs f+tot ys f :=by
  induction xs with
  |nil=>simp [tot]
  |cons x t ih=>simp [tot] at ih ⊢;omega
private theorem domain : ∀i : I,V.Perm (lower i++(lower i).map (fun x=>flip x i)) :=by native_decide
private theorem split (v : List Nat) (s : Nat→Bool) (b : Bool) (f : Nat→Nat) :
    tot (v.filter (fun x=>s x==b)) f+tot (v.filter (fun x=>s x==(!b))) f=tot v f :=by
  induction v with
  |nil=>simp [tot]
  |cons x t ih=>cases u:s x <;> cases b <;> simp [u,tot,List.filter_cons] at * <;>omega

def incid (G : Layers) (i j : I) (x : Nat) :=Character66.copies G x i+Character66.copies G x j
def four (G : Layers) (x : Nat) (i j : I) :=incid G i j x+incid G i j (opp x i j)
private theorem full (G : Layers) (H : Nat→Bool) (ok : Legal G H) (i : I) :
    tot V (fun x=>Character66.copies G x i)=2*col G i := by
  have p:=permTotal _ _ (domain i) (fun x=>Character66.copies G x i)
  rw [app] at p
  have same : tot ((lower i).map (fun x=>flip x i)) (fun x=>Character66.copies G x i)=col G i := by
    unfold tot col
    simp only [tot,List.map_map,Function.comp_def]
    apply congrArg List.sum;apply List.map_congr_left;intro x hx
    have xm: x∈V:=(List.mem_filter.mp hx).1
    unfold Character66.copies;rw [ok.symm false x xm i,ok.symm true x xm i]
  rw [same] at p
  change _=col G i+col G i at p
  omega
private theorem atMostSix (G : Layers) (H : Nat→Bool) (ok : Legal G H) (x : Nat) (hx : x∈V)
    (i j : I) (ij : i≠j) : four G x i j≤6 := by
  have one (l : Bool) : (atE G l x i).toNat+(atE G l x j).toNat+
      (atE G l (opp x i j) i).toNat+(atE G l (opp x i j) j).toNat≤3 := by
    have sq:=ok.square l x hx i j ij
    cases a:atE G l x i <;> cases b:atE G l x j <;>
      cases c:atE G l (opp x i j) i <;> cases d:atE G l (opp x i j) j <;> simp_all
  have a:=one false;have b:=one true;unfold four incid Character66.copies;omega

private theorem ends : ∀x : W, ∀i j : I,
    flip (opp x.val i j) i=flip x.val j ∧ flip (opp x.val i j) j=flip x.val i := by native_decide
def fourH (H : Nat→Bool) (x : Nat) (i j : I) :=
  (H x).toNat+(H (flip x i)).toNat+(H (flip x j)).toNat+(H (opp x i j)).toNat
private theorem row (G : Layers) (H : Nat→Bool) (ok : Legal G H) (x : Nat) (hx : x∈V)
    (i j : I) (ij : i≠j) : four G x i j ≤4+2*fourH H x i j := by
  have cap:=atMostSix G H ok x hx i j ij
  by_cases z:fourH H x i j=0
  · have hz : H x=false ∧ H (flip x i)=false ∧ H (flip x j)=false ∧ H (opp x i j)=false := by
      simpa [fourH,and_assoc] using z
    have one (v : Nat) (inV:v∈V) (k : I) (v0:H v=false) (v1:H (flip v k)=false) :
        Character66.copies G v k≤1 :=by
      have no:=ok.vertical v inV k
      cases lo:atE G false v k <;> cases hi:atE G true v k <;> simp_all [Character66.copies]
    have inv:=ends ⟨x,vertex x hx⟩ i j
    have diag:opp x i j∈V:=flipClosed _ (flipClosed _ hx i) j
    have a:=one x hx i hz.1 hz.2.1;have b:=one x hx j hz.1 hz.2.2.1
    have c:=one (opp x i j) diag i hz.2.2.2 (inv.1 ▸ hz.2.2.1)
    have d:=one (opp x i j) diag j hz.2.2.2 (inv.2 ▸ hz.2.1)
    unfold four incid;omega
  · omega

private theorem stay (a : W) (b : Bool) (i j : I)
    (no : a.val.testBit i.val=false) (nj : a.val.testBit j.val=false) (f : Nat→Nat) :
    tot (half a b) (fun x=>f (opp x i j))=tot (half a b) f := by
  have p:=perm1 a b i (fun z=>f (flip z j))
  have q:=perm1 a (b ^^ a.val.testBit i.val) j f
  simpa [opp,no,nj] using p.trans q

theorem lowPair (G : Layers) (H : Nat→Bool) (ok : Legal G H) (cs : ∀i,col G i=85)
    (a : W) (b : Bool) (nz : a.val≠0) (i j : I) (ne:i≠j)
    (no : a.val.testBit i.val=false) (nj : a.val.testBit j.val=false) : 5≤holes H a b := by
  have incidences:=split V (side a) b (incid G i j)
  change tot (half a b) (incid G i j)+tot (half a (!b)) (incid G i j)=tot V (incid G i j) at incidences
  have sum : tot V (incid G i j)=340 := by
    unfold incid;rw [totalAdd,full G H ok,full G H ok,cs,cs]
  rw [sum] at incidences
  have face (s : Bool): tot (half a s) (fun x=>four G x i j) = 2*tot (half a s) (incid G i j) :=by
    unfold four;rw [totalAdd,stay a s i j no nj];omega
  have q:=totalLe (half a (!b)) _ (fun _=>6) (fun x hx=>atMostSix G H ok x (slice a (!b) x hx) i j ne)
  have t:=totalLe (half a b) _ _ (fun x hx=>row G H ok x (slice a b x hx) i j ne)
  rw [face,totalConst,sideSize a (!b) nz] at q
  rw [face,totalAdd,totalConst,sideSize a b nz,totalMul] at t
  have aggregate : tot (half a b) (fun x=>fourH H x i j)=4*holes H a b :=by
    unfold fourH
    repeat rw [totalAdd]
    rw [stay a b i j no nj (fun x=>(H x).toNat),perm1 a b i (fun x=>(H x).toNat),
        perm1 a b j (fun x=>(H x).toNat),no,nj]
    simp only [Bool.xor_false];unfold holes;omega
  rw [aggregate] at t
  omega

private theorem outside : ∀a : W,rank a≤5 → axes.any (fun i=>axes.any (fun j=>
    i != j && !(a.val.testBit i.val) && !(a.val.testBit j.val)))=true := by native_decide
theorem allCharacters (G : Layers) (H : Nat→Bool) (ok : Legal G H) (cs : ∀i,col G i=85)
    (h40 : hcount H=40) (a : W) (b : Bool) (nz : a.val≠0) :
    (if rank a≤5 then 5 else if rank a=6 then 1 else 3)≤holes H a b := by
  by_cases light:rank a≤5
  · obtain ⟨i,_,j,_,bits⟩:=(by simpa only [List.any_eq_true] using outside a light :
      ∃i∈axes,∃j∈axes,(i != j && !(a.val.testBit i.val) && !(a.val.testBit j.val))=true)
    simp at bits
    simp only [if_pos light];exact lowPair G H ok cs a b nz i j bits.1.1 bits.1.2 bits.2
  · have mx : ∀x : W,rank x≤7 :=by native_decide
    have z:=characterHigh G H ok cs h40 a b nz
    simp only [if_neg light]
    by_cases h:rank a=6
    · simpa [h] using z.1 h
    · have y:=mx a;have h7:rank a=7:=by omega
      simpa [h] using z.2 h7

#print axioms lowPair
#print axioms allCharacters
end Low66
