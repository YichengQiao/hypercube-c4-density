import Std

namespace Moment69
set_option maxRecDepth 12000
abbrev Axis := Fin 6
abbrev Root := Fin 122
def rows := (((include_str "marked.txt").splitOn "\n").filter (· != "")).map
  (fun row=>((row.splitOn " ").map String.toNat!).toArray) |>.toArray
def on (g : Root) (x : Nat) (i : Axis) :=
  let t:=2^i.val
  (rows[g.val]![i.val]!).testBit (x%t+(x/(2*t))*t)
def vertices (h j : Axis) (b s : Bool) :=
  (List.range 64).filter (fun x=>x.testBit h.val==b && x.testBit j.val==s)
def count (h j : Axis) (b s : Bool) (f : Nat→Nat) :=
  ((vertices h j b s).map f).sum
def transverse (g : Root) (h j : Axis) (s : Bool) :=
  count h j false s (fun x=>(on g x h).toNat)
def within (g : Root) (h j : Axis) (b s : Bool) :=
  count h j b s fun x=>((List.finRange 6).filter fun k=>
    k != h && k != j && !x.testBit k.val && on g x k).length
def degree (g : Root) (h : Axis) (x : Nat) :=
  ((List.finRange 6).filter (fun k=>k != h && on g x k)).length
def moment (g : Root) (h j : Axis) (b s : Bool) :=
  count h j b s fun x=>if on g x j then
    (degree g h x)^2 * degree g h (x ^^^ 2^j.val) else 0

structure Sig where
  near : Nat
  far : Nat
  across : Nat
  cubic : Nat
  deriving DecidableEq
def sig (g : Root) (h j : Axis) (b s : Bool) : Sig :=
  ⟨within g h j b s, within g h j b (!s), transverse g j h b, moment g h j b s⟩
def small : Sig := ⟨20,22,11,441⟩
def large : Sig := ⟨20,22,12,463⟩
def pairOK (a b : Sig) := (a = small ∧ b = large) ∨ (a = large ∧ b = small)

theorem anchored (g : Root) (h j : Axis) (s : Bool) (ne : h≠j)
    (x : transverse g h j s=14) (y : transverse g h j (!s)=11)
    (a : within g h j false s+within g h j true s=40)
    (b : within g h j false (!s)+within g h j true (!s)=44) :
    pairOK (sig g h j false s) (sig g h j true s) := by
  unfold pairOK
  native_decide +revert

theorem completion (g : Root) (h j : Axis) (b s : Bool) (ne : h≠j) :
    (sig g h j b s = small → 13≤transverse g h j s) ∧
    (sig g h j b s = large → 12≤transverse g h j s) :=by
  native_decide +revert

structure Completion (z : Sig) (n : Nat) where
  g : Root
  h : Axis
  j : Axis
  b : Bool
  s : Bool
  ne : h≠j
  signature : sig g h j b s=z
  number : transverse g h j s=n

private theorem price {z : Sig} {n : Nat} (r : Completion z n) :
    (z=small → 13≤n) ∧ (z=large → 12≤n):=by
  have p:=completion r.g r.h r.j r.b r.s r.ne
  rw [r.signature,r.number] at p
  exact p

theorem interface (g : Root) (h j : Axis) (s : Bool) (ne : h≠j)
    (x : transverse g h j s=14) (y : transverse g h j (!s)=11)
    (a : within g h j false s+within g h j true s=40)
    (b : within g h j false (!s)+within g h j true (!s)=44)
    (u v : Nat) (left : Completion (sig g h j false s) u)
    (right : Completion (sig g h j true s) v) : 25≤u+v:=by
  have p:=price left
  have q:=price right
  rcases anchored g h j s ne x y a b with z|z
  · have l:=p.1 z.1
    have r:=q.2 z.2
    omega
  · have l:=p.2 z.1
    have r:=q.1 z.2
    omega

/-- The marked anchor is the union of cells 2 and 3. Side s denotes
    cell 3. The two completions share its oriented five-cube sections. -/
def BadCompletion := ∃ (g : Root) (h j : Axis) (s : Bool) (u v : Nat),
  h≠j ∧ transverse g h j s=14 ∧ transverse g h j (!s)=11 ∧
  within g h j false s+within g h j true s=40 ∧
  within g h j false (!s)+within g h j true (!s)=44 ∧
  transverse g j h false+transverse g j h true=23 ∧
  Nonempty (Completion (sig g h j false s) u) ∧
  Nonempty (Completion (sig g h j true s) v) ∧ u+v=23

theorem excludes : ¬ BadCompletion :=by
  rintro ⟨g,h,j,s,u,v,ne,x,y,a,b,_,⟨l⟩,⟨r⟩,n⟩
  have p:=interface g h j s ne x y a b u v l r
  omega

#print axioms excludes
#print axioms anchored
#print axioms completion
#print axioms interface
end Moment69
