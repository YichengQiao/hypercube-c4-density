import TargetWedge

namespace Petal56
open Wedge56 Target56
set_option maxRecDepth 60000
set_option maxHeartbeats 4000000

def sq (x i j : Nat) : Face := (8*x+i,8*x+j,8*(x+2^i)+j,8*(x+2^j)+i)
def base := sq 0 1 0
def normalAxes : List Nat := [2,3,4,5,6,7]
def nearVertices : List Nat := [0,1,2,3]
def arms (G : Graph) (k : Nat) :=
  (G k).toNat + (G (16+k)).toNat + (G (8+k)).toNat + (G (24+k)).toNat
def wall (k : Nat) := sq 0 k 1
def walls (k : Nat) := [sq 0 k 0,sq 2 k 0,wall k,sq 1 k 1]
def band := normalAxes.flatMap walls
def inBand (q : Face) : Bool :=
  let x := q.1/8
  let j := q.2.1%8
  decide (2≤q.1%8) && ((j==0 && (x==0 || x==2)) || (j==1 && x≤1))

private theorem prism :
    ∀ a b c d A B C D : Bool, (A && B && C && D)=false →
    a.toNat + b.toNat + c.toNat + d.toNat + (!(a || A || b)).toNat ≤
    3 + (a && c && !B).toNat + (b && d && !C).toNat +
        (a && b && !A).toNat + (c && d && !D).toNat := by decide

private theorem strip (G : Graph) (h0 : G 1=false) (h1 : G 0=false)
    (h2 : G 16=false) (h3 : G 9=false) (k : Nat)
    (hc : full G (sq (2^k) 1 0)=0) :
    arms G k + blank G (wall k) ≤ 3 + total (walls k) (opposite G) := by
  have h := prism (G k) (G (16+k)) (G (8+k)) (G (24+k))
    (G (8*2^k+1)) (G (8*2^k+0)) (G (8*(2^k+2)+0)) (G (8*(2^k+1)+1))
  have notcap : (G (8*2^k+1) && G (8*2^k+0) && G (8*(2^k+2)+0) && G (8*(2^k+1)+1))=false := by
    change (G (8*2^k+1) && G (8*2^k+0) && G (8*(2^k+2)+0) && G (8*(2^k+1)+1)).toNat=0 at hc
    exact Bool.toNat_eq_zero.mp hc
  specialize h notcap
  simpa [arms,wall,walls,sq,blank,total,opposite,Nat.mul_add,Nat.add_assoc,
    Nat.add_comm,Nat.add_left_comm,h0,h1,h2,h3,Bool.and_assoc,Bool.and_comm,
    Bool.and_left_comm,Bool.or_assoc,Bool.or_comm,Bool.or_left_comm] using h

private theorem totalFilterLe (l : List α) (p : α → Bool) (f : α → Nat) :
    total (l.filter p) f ≤ total l f := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    by_cases hh : p x
    · rw [List.filter_cons_of_pos hh]
      exact Nat.add_le_add_left ih _
    · rw [List.filter_cons_of_neg hh]
      change _ ≤ f x + total l f
      omega

private theorem totalSupported (l : List α) (p : α → Bool) (f : α → Nat)
    (hh : ∀x∈l,p x=false → f x=0) : total l f=total (l.filter p) f := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hi := ih (fun y hy => hh y (by simp [hy]))
    cases h : p x
    · rw [List.filter_cons_of_neg (by simp [h])]
      exact (show f x + total l f = _ by rw [hh x (by simp) h,Nat.zero_add]; exact hi)
    · rw [List.filter_cons_of_pos h]
      exact congrArg (f x + ·) hi

private theorem through : faces.filter (fun f => (boundary f).contains 1) =
    base :: normalAxes.map wall := by decide +kernel
private theorem allSide : faces.filter inBand = band := by decide +kernel
private theorem allRoots : vertices.filter (fun v => nearVertices.contains v) = nearVertices := by decide
private theorem caps : normalAxes.all (fun k => faces.contains (sq (2^k) 1 0))=true := by decide +kernel

private theorem blankCases (G : Graph) (f : Face) : blank G f=0 ∨ blank G f=1 := by
  rcases f with ⟨a,b,c,d⟩
  have h : ∀ z : Bool, z.toNat=0 ∨ z.toNat=1 := by decide
  exact h (!(G a || G b || G c || G d))

private theorem rootDegree (G : Graph) (h0 : G 1=false) (h1 : G 0=false)
    (h2 : G 16=false) (h3 : G 9=false) :
    total nearVertices (degree G) = total normalAxes (arms G) := by
  change ((G 0).toNat + ((G 1).toNat + ((G 2).toNat + ((G 3).toNat + ((G 4).toNat + ((G 5).toNat + ((G 6).toNat + ((G 7).toNat + (0))))))))) + (((G 0).toNat + ((G 9).toNat + ((G 10).toNat + ((G 11).toNat + ((G 12).toNat + ((G 13).toNat + ((G 14).toNat + ((G 15).toNat + (0))))))))) + (((G 16).toNat + ((G 1).toNat + ((G 18).toNat + ((G 19).toNat + ((G 20).toNat + ((G 21).toNat + ((G 22).toNat + ((G 23).toNat + (0))))))))) + (((G 16).toNat + ((G 9).toNat + ((G 26).toNat + ((G 27).toNat + ((G 28).toNat + ((G 29).toNat + ((G 30).toNat + ((G 31).toNat + (0))))))))) + (0)))) =
    ((G 2).toNat + (G 18).toNat + (G 10).toNat + (G 26).toNat) + (((G 3).toNat + (G 19).toNat + (G 11).toNat + (G 27).toNat) + (((G 4).toNat + (G 20).toNat + (G 12).toNat + (G 28).toNat) + (((G 5).toNat + (G 21).toNat + (G 13).toNat + (G 29).toNat) + (((G 6).toNat + (G 22).toNat + (G 14).toNat + (G 30).toNat) + (((G 7).toNat + (G 23).toNat + (G 15).toNat + (G 31).toNat) + (0))))))
  simp only [h0,h1,h2,h3,Bool.toNat_false]
  omega

/-- Normalized physical frame: the empty square has vertices 0,1,2,3 and the
    proposed transversal is the edge (0,2), sparse edge identifier 1. -/
theorem normalized_no_common_edge (G : Graph)
    (he : countEdges G=683) (hc : ∀ f∈faces, full G f=0)
    (hb : blank G base=1)
    (hit : ∀f∈faces, blank G f=1 → (boundary f).contains 1=true) : False := by
  have hs : !(G 1 || G 0 || G 16 || G 9)=true := by simpa [base,sq,blank] using hb
  have hp : G 1=false ∧ G 0=false ∧ G 16=false ∧ G 9=false := by simpa [and_assoc] using hs
  obtain ⟨h0,h1,h2,h3⟩ := hp
  have glob := targetIdentity G hc he
  have fill := leTotal normalAxes _ _ (fun k hk =>
    strip G h0 h1 h2 h3 k (hc _ (by simpa using List.all_eq_true.mp caps k hk)))
  rw [plusTotal,plusTotal,constantTotal] at fill
  have summed := sumFlat normalAxes walls (opposite G)
  have bo := totalFilterLe faces inBand (opposite G)
  rw [allSide] at bo
  change total band (opposite G) = _ at summed
  rw [←summed] at fill
  have z := totalSupported faces (fun f => (boundary f).contains 1) (blank G) (by
    intro f hf no
    rcases blankCases G f with zero | one
    · exact zero
    · exact Bool.noConfusion (no.symm.trans (hit f hf one)))
  rw [through] at z
  have zl : total faces (blank G) = 1 + total normalAxes (fun k => blank G (wall k)) := by
    simpa [total,hb,List.map_map,Function.comp_def] using z
  have roots := totalFilterLe vertices (fun v => nearVertices.contains v) (fun v => charge (degree G v))
  rw [allRoots] at roots
  have hd := rootDegree G h0 h1 h2 h3
  have localC : ∀v∈nearVertices, 5 ≤ degree G v + charge (degree G v) := by
    intro v _
    have bound := sizeBound G (star v)
    change degree G v ≤ (star v).length at bound
    have b : degree G v<9 := by simpa [star,axes] using Nat.lt_succ_of_le bound
    have tab : ∀i:Fin 9, 5≤i.val+charge i.val := by decide
    exact tab ⟨degree G v,b⟩
  have vc := leTotal nearVertices _ _ localC
  rw [constantTotal,plusTotal] at vc
  have nv : nearVertices.length=4 := rfl
  have nk : normalAxes.length=6 := rfl
  rw [nv,hd] at vc
  rw [nk] at fill
  omega

#print axioms normalized_no_common_edge
end Petal56
