import Actual76
import Degree276
import Tight76
import Terminal276

namespace Large76
open Core75 Fold75 Degree75 Edge76 Charges76 Problem76 Problem76.Instance Repair75
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

theorem purchases (p:Instance) (c:p.cut x i) (d:p.cut z j) (n:disjoint x i z j)
    (cx:p.E x p.k=true) (dz:p.E z p.k=true)
    (u:p.buy (slot x j)) (v:p.buy e) : e=slot x j ∨ e=slot z i := by
  by_cases f:e=slot x j
  · exact .inl f
  obtain ⟨_,_,_,_,_,_,t⟩:=Actual76.pair p c d n cx dz v u f
  rcases t with t|t
  · exact .inl t.1
  · exact .inr t.2

theorem absent (p:Instance) (picks:∀ e,p.buy e → e=slot x j ∨ e=slot z i)
    (t:Nat) (h:t∈V) (bi:b≠i) (bj:b≠j) : p.R t b=false := by
  cases v:p.R t b
  · rfl
  have a:p.buy (slot t b) := ⟨good t b h,(get _ t b).trans v⟩
  rcases picks _ a with eq|eq
  · exact (bj (congrArg Prod.fst eq)).elim
  · exact (bi (congrArg Prod.fst eq)).elim

theorem arms (p:Instance) (c:p.cut x i) (nil:p.nils x i=0)
    (picks:∀ e,p.buy e → e=slot x j ∨ e=slot z i)
    (eq:step x m=z) (ij:i≠j) (im:i≠m)
    (bk:b≠p.k) (bi:b≠i) (bj:b≠j) (bm:b≠m) :
    p.E x b≠p.E (step x i) b := by
  intro same
  cases u:p.E x b
  · have a:=Sites75.one axes Sites75.nodup b (Sites75.member b) (p.hole x i)
    change p.hole x i b≤p.nils x i at a
    simp [hole,bk,bi,←same,u,nil] at a
  · have ov:p.overlap x i b:=⟨bi,bk,u,same.symm.trans u⟩
    rcases picks _ (p.buys c ov) with f|f
    · exact bj (tag x i b j _ bi (Ne.symm ij) (p.aimed x i b) (.inl f))
    · rw [←eq] at f
      exact bm (tag x i b m _ bi (Ne.symm im) (p.aimed x i b) (.inr (.inr f)))

theorem disagree (p:Instance) (tight:p.tight) (hx:x∈V)
    (picks:∀ e,p.buy e → e=slot x j ∨ e=slot z i)
    (cx:p.E x p.k=true) (dy:p.E (step x b) p.k=true)
    (bk:b≠p.k) (bi:b≠i) (bj:b≠j) : p.E x b≠p.E (step x p.k) b := by
  obtain ⟨t,s⟩:=p.exactVertical tight b bk x hx
  rw [absent p picks x hx bi bj,absent p picks _ (small _ _ hx) bi bj] at s
  have no : ∀ u v:Bool,twin (true,true,u,v)=0 → solid (true,true,u,v)=0 → u≠v := by
    decide +kernel
  simp only [shape,cx,dy] at t s
  exact no _ _ t s

theorem physical (p:Instance) (c:p.cut x i) (d:p.cut z j) (n:disjoint x i z j)
    (cx:p.E x p.k=true) (dz:p.E z p.k=true) (val:p.a=2)
    (ij:i≠j) (im:i≠m) (jm:j≠m) (mk:m≠p.k) (eq:step x m=z)
    (buyX:p.buy (slot x j)) (buyZ:p.buy (slot z i))
    (h:p.overlap x i j) (v:p.overlap x i m) :
    Terminal276.Site p.E p.k i j m x := by
  obtain ⟨hp,s,_,_⟩:=p.separated c d n
  have picks:∀ e,p.buy e → e=slot x j ∨ e=slot z i :=
    fun _ z => purchases p c d n cx dz buyX z
  have a:=s.1.1
  unfold cross at a
  have ui:p.E (step x i) p.k=false:=by
    cases q:p.E (step x i) p.k
    · rfl
    · simp [cx,q] at a
  have mismatch:=disagree p hp c.1 picks cx (show p.E (step x m) p.k=true by rw [eq,dz])
    mk (Ne.symm im) (Ne.symm jm)
  have upper:p.E (step x p.k) m=false:=by
    cases q:p.E (step x p.k) m
    · rfl
    · exact (mismatch (v.2.2.1.trans q.symm)).elim
  have deg:=Degree276.measured p c d n cx dz val ij im jm mk eq buyX buyZ
  exact {
    ti := cx, ui := ui, no := c.2.2.2, full := p.full hp x c.1 j buyX,
    ly := h.2.2.2, bridge := v.2.2.1, lyM := v.2.2.2, upM := upper,
    arms := fun _ bk bi bj bm => arms p c s.2.1 picks eq ij im bk bi bj bm,
    disagree := fun _ bk bi bj _ dy => disagree p hp c.1 picks cx dy bk bi bj,
    nonempty := fun b _ _ _ _ => (p.exactVertical hp i c.2.1 _ (small x b c.1)).1,
    dx := deg.dx, dy := deg.dy, ux := deg.ux, uy := deg.uy, fx := deg.fx,
    fux := deg.fux, together := deg.together, fy := deg.fy, fuy := deg.fuy,
    dj := deg.dj, fj := deg.fj, normals := deg.normals }

theorem impossible (p:Instance) (c:p.cut x i) (d:p.cut z j) (n:disjoint x i z j)
    (cx:p.E x p.k=true) (dz:p.E z p.k=true) (a:2≤p.a) : False := by
  obtain ⟨val,m,ij,im,jm,mk,eq,bx,bz,ix,mx,jz,mz⟩:=Actual76.form p c d n cx dz a
  have rev:disjoint z j x i :=
    ⟨Ne.symm n.1,Ne.symm n.2.2.1,Ne.symm n.2.1,Ne.symm n.2.2.2⟩
  have back:step z m=x:=by rw [←eq,twice]
  have t:=physical p c d n cx dz val ij im jm mk eq bx bz ix mx
  have u:=physical p d c rev dz cx val (Ne.symm ij) jm im mk back bz bx jz mz
  rw [←eq] at u
  exact Terminal276.impossible p.r p.k i j m x c.1 c.2.1 d.2.1 mk ij im jm p.odd t u

#print axioms physical
#print axioms impossible
end Large76
