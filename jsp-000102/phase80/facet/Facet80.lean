import Facet79
namespace Facet80
open Light71 Boundary69 QuarterCuts69 Full62
set_option maxHeartbeats 1200000

def D (k : Nat) := min (32+4*k) (min (40+k-k%2) 48)

private theorem chart : ∀ a : Fin 4, ∀ b : Fin 5, ∀ c : Fin 7,
    let u:=a.val;let v:=b.val;let w:=c.val;let x:=13-(u+v+w)
    u≤v → v≤w → w≤x → 169≤D u+D v+D w+D x →
    (u=2 ∧ v=3 ∧ w=4 ∧ x=4 ∨ u=3 ∧ v=3 ∧ w=3 ∧ x=4) ∧
    D u+D v+D w+D x=170 := by decide +kernel

theorem sortedHoles (u v w x : Nat) (ab:u≤v) (bc:v≤w) (cd:w≤x)
    (sum:u+v+w+x=13) (price:169≤D u+D v+D w+D x) :
    (u=2 ∧ v=3 ∧ w=4 ∧ x=4 ∨ u=3 ∧ v=3 ∧ w=3 ∧ x=4) ∧
    D u+D v+D w+D x=170 := by
  have m:=chart ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨w,by omega⟩
  dsimp only at m
  rw [show 13-(u+v+w)=x by omega] at m
  exact m ab bc cd price

/-- External matching input on physical chambers and joining sites. -/
def checked (n : Nat) :=
  ∀ g h i j k s, h≠j → i≠j → h≠k → i≠k → j≠k → Columns73.data g h i s →
    interior g h i s=246 → Columns73.lowest g h i s 38 →
    joins g i j s=38 → joins g i k s=n →
    Joint73.Refutation (Frame72.board g h i s) 85 [] [] []

theorem excludes (prev:Profile74.Finite) (n : Nat) (cases:checked n)
    (g:Graph) (ok:free g) (h i j k:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (hk:h≠k) (ik:i≠k) (jk:j≠k) (s:Bool) (A:Paper70.ProfileA g h)
    (heavy:joins g i h s=51) (p:interior g h i s=246)
    (q:joins g i j s=38) : joins g i k s ≠ n := by
  intro b
  have lo : Columns73.lowest g h i s 38 :=
    ⟨fun l hl il => Profile74.excludes37 prev g ok h A i l ne.1 hl il s heavy,
     j,ne.2.1,ne.2.2,q⟩
  exact Joint73.physical g ok h i ne.1 s A heavy
    (cases g h i j k s ne.2.1 ne.2.2 hk ik jk (Columns73.actual g ok h i ne.1 s A heavy).1 p lo q b)

theorem unique (prev:Profile74.Finite) (cases:checked 38)
    (g:Graph) (ok:free g) (h i j k:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (hk:h≠k) (ik:i≠k) (jk:j≠k) (s:Bool) (A:Paper70.ProfileA g h)
    (heavy:joins g i h s=51) (p:interior g h i s=246)
    (q:joins g i j s=38) : 39 ≤ joins g i k s := by
  have lb:=Profile74.excludes37 prev g ok h A i k ne.1 hk ik s heavy
  have m:=excludes prev 38 cases g ok h i j k ne hk ik jk s A heavy p q
  omega
#print axioms sortedHoles
#print axioms unique

/-- Exactly one 38 and a specified 39, with a third count at most 40. -/
def low39 :=
  ∀ g h i j k l s, h≠j → i≠j → h≠k → i≠k → j≠k → h≠l → i≠l → j≠l → k≠l →
    Columns73.data g h i s → interior g h i s=246 →
    (∀ a,h≠a → i≠a → j≠a → 39≤joins g i a s) →
    joins g i j s=38 → joins g i k s=39 → joins g i l s≤40 →
    Joint73.Refutation (Frame72.board g h i s) 85 [] [] []

theorem gap (prev:Profile74.Finite) (f38:checked 38) (f39:low39)
    (g:Graph) (ok:free g) (h i j k l:Axis) (ne:h≠i ∧ h≠j ∧ i≠j)
    (hk:h≠k) (ik:i≠k) (jk:j≠k) (hl:h≠l) (il:i≠l) (jl:j≠l) (kl:k≠l)
    (s:Bool) (A:Paper70.ProfileA g h) (heavy:joins g i h s=51)
    (p:interior g h i s=246) (q:joins g i j s=38) (v:joins g i k s=39) :
    41 ≤ joins g i l s := by
  have lo (a : Axis) (ha:h≠a) (ia:i≠a) (ja:j≠a) :=
    unique prev f38 g ok h i j a ne ha ia ja s A heavy p q
  have m : ¬joins g i l s≤40 := fun u =>Joint73.physical g ok h i ne.1 s A heavy
    (f39 g h i j k l s ne.2.1 ne.2.2 hk ik jk hl il jl kl
      (Columns73.actual g ok h i ne.1 s A heavy).1 p lo q v u)
  omega
#print axioms gap
end Facet80
