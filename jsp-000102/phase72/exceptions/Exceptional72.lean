import Paper72

namespace Exceptional72
open Full62 Charge72 Joint72 Frame72 Paper72
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

abbrev Pairs := List (Nat × Nat)
structure Record where
  occupied : Nat
  left : Pairs
  right : Pairs
  far : Pairs
  triples : List Nat

def seed (r : Record) : Graph := r.occupied.testBit
def extendsSeed (r : Record) (g : Graph) := ∀ e, seed r e = true → g e = true
def points := pairBase 7 6
def rest (p : Pairs) := points.filter (fun i => !(ends p).contains i)
def partOK (p : Pairs) := (ends p ++ rest p ++ []).Perm points
def part (p : Pairs) (h : partOK p) : Partition points := ⟨p,rest p,[],h⟩
def marks (r : Record) : Mask := fun x => r.triples.contains x
def spare (r : Record) (p : Pairs) :=
  r.triples.all (fun x => !(ends p).contains x)
def checkRel (r : Record) (p : Pairs) (d o : Axis) (s : Bool) :=
  p.all fun pair => (List.finRange 8).any fun j =>
    let a := move o s pair.1
    let b := move o s pair.2
    decide (d≠j ∧ o≠j ∧ a<256 ∧ b=step a j ∧
      on (seed r) a j=true ∧ on (seed r) (step a d) j=true)
def cost (p : Pairs) := p.length + (rest p).length
def bonus (g : Graph) (r : Record) := weight points (both (board g 7 6 false).H (marks r))
def Good (r : Record) : Prop :=
  partOK r.left ∧ partOK r.right ∧ partOK r.far ∧
  spare r r.left = true ∧ spare r r.right = true ∧ spare r r.far = true ∧
  checkRel r r.left 6 7 false = true ∧ checkRel r r.right 6 7 true = true ∧
  checkRel r r.far 7 6 true = true ∧
  cost r.left + cost r.right + cost r.far < 85 + 36 + bonus (seed r) r

instance (r : Record) : Decidable (Good r) := by unfold Good partOK; infer_instance

private theorem validRel (g : Graph) (r : Record) (inc : extendsSeed r g)
    (p : Pairs) (hp : partOK p) (d o : Axis) (s : Bool) (ok : checkRel r p d o s=true) :
    valid (common g d o (move o s)) [] (part p hp) := by
  constructor
  · intro z hz
    change z∈p at hz
    obtain ⟨j,_,works⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok z hz)
    obtain ⟨a,b,c,e,l,f⟩ := of_decide_eq_true works
    exact ⟨j,a,b,c,e,inc _ l,inc _ f⟩
  · exact fun _ h => h

private theorem unmarked (r : Record) (p : Pairs) (hp : partOK p)
    (ok : spare r p=true) : exposedSet (part p hp) (marks r) := by
  intro i hi hin
  have mem : i ∈ r.triples := by simpa [marks] using hi
  have a := List.all_eq_true.mp ok i mem
  have b : i ∈ ends p := by simpa [part] using hin
  simp [b] at a

private theorem monotone (g : Graph) (r : Record) (inc : extendsSeed r g) :
    bonus (seed r) r ≤ bonus g r := by
  apply totalLe
  intro x _
  change (on (seed r) x 7 && marks r x).toNat ≤ (on g x 7 && marks r x).toNat
  have t : on (seed r) x 7 = true → on g x 7 = true := inc _
  cases a:on (seed r) x 7 <;> cases b:on g x 7 <;> simp_all

theorem physicalPacking (r : Record) (g : Graph) (good : Good r) (inc : extendsSeed r g) :
    packing (board g 7 6 false) 85 := by
  obtain ⟨p,q,u,x,y,z,a,b,c,score⟩ := good
  refine ⟨part r.left p, part r.right q, part r.far u,
    validRel g r inc _ p 6 7 false a, validRel g r inc _ q 6 7 true b,
    validRel g r inc _ u 7 6 true c, marks r,
    unmarked r _ p x, unmarked r _ q y, unmarked r _ u z, Or.inr (Or.inr ?_)⟩
  change cost r.left + cost r.right + cost r.far < 85 + 36 + bonus g r
  have := monotone g r inc
  omega

-- Begin physical records
def chart0 : Record :=
  ⟨0x1020200050003080808090c050e0e00111202101016071811081b0c191619200120232401262620292222200d0e0d30302031243516061829301b34340e3b0001000304040603000902090c09020d101012030405041300081a181c050a0e2000022300242624082908232c242822000132321035301320390a222805303b00010201040402070801080304010e0e001112121411140718181203181c0e1c2020022320212007082928282c2c0e073011302314141614302912392c292c3b8001828280858003888888090c858e8e8091129190909694989188930c9996918081a023a48126a6a029a2a2a08d8e8db0b0a091a43596a69829b09bb4b48e3b,
  [(0,32),(1,5),(3,35),(4,12),(6,38),(7,23),(9,11),(13,45),(14,30),(15,47),(16,20),(17,19),(18,22),(26,27),(28,29),(34,42),(36,37),(39,55),(41,57),(43,59),(44,60),(46,62),(48,50),(49,51),(52,53),(56,58),(61,63)],
  [(0,32),(3,35),(6,7),(8,10),(17,25),(20,52),(22,23),(28,60),(31,63),(40,41),(44,46),(45,47),(51,55),(56,57),(58,62)],
  [(0,32),(1,5),(3,7),(4,12),(6,38),(9,13),(10,14),(11,15),(16,20),(17,25),(18,26),(19,51),(22,30),(27,59),(28,29),(34,50),(35,43),(36,37),(39,47),(40,42),(41,45),(44,46),(48,56),(49,57),(52,53),(55,63),(58,62)], [2,21,24,33,54]⟩

def chart1 : Record :=
  ⟨0x1020200050003080808090c050e0e00111202101016071811081b0c191619200120232401262620292222200d0e0d30302031243516061829301b34340e3b0001000304040603000902090c09020d101012030405041300081a181c050a0e0000022300242624082908232c242822000132321035301320390a222805303b00010201040402070801080304010e0e001112121411140718181203181c0e1c2020022320212007082928282c2c0e073011302314141614302912392c292c3b8001828280858003888888090c858e8e8091129190909694989188930c999691a081a023a48126a6a029a2a2a08d8e8db0b0a091a43596a69829b09bb4b48e3b,
  [(0,32),(1,5),(2,34),(3,7),(4,20),(6,38),(8,12),(9,13),(10,14),(11,15),(16,17),(22,30),(24,26),(27,59),(28,29),(31,63),(35,43),(36,37),(39,55),(40,44),(41,57),(45,61),(46,47),(48,56),(49,51),(52,53),(58,62)],
  [(0,32),(6,14),(10,11),(20,22),(25,57),(28,60),(35,39),(36,44),(40,41),(45,47),(50,51),(52,53),(56,58),(62,63)],
  [(0,1),(2,34),(3,7),(4,5),(6,38),(8,12),(9,25),(10,14),(13,45),(15,31),(16,17),(20,52),(22,30),(24,26),(27,59),(28,29),(35,43),(36,37),(39,47),(40,41),(44,46),(48,50),(49,57),(51,55),(53,61),(56,58),(62,63)], [18,19,21,23,33,42,54]⟩

def chart2 : Record :=
  ⟨0x1020200050003080808090c050e0e00111202101016071811081b0c191619200120232401262620292222200d0e0d30302031243516061829301b34340e3b0001000304040603000902090c09020d101012030405041300081a181c050a0e0000022300242624082908232c242822000132321035301320390a222805303b00010202040104070808020308010e0e001112111414120718111803141c0e1c2001202304212007202928282c2c0e073030122330141614182912392c292c3b8001828280858003888888090c858e8e8091129190909694989188930c999691a081a023a48126a6a029a2a2a08d8e8db0b0a091a43596a69829b09bb4b48e3b,
  [(0,32),(2,34),(4,5),(6,7),(8,12),(9,13),(10,14),(11,43),(17,21),(18,26),(20,52),(22,23),(25,57),(27,31),(28,60),(33,35),(36,38),(37,45),(39,55),(40,44),(42,58),(46,47),(48,50),(49,53),(51,59),(54,62),(61,63)],
  [(0,16),(3,35),(6,7),(8,10),(9,25),(12,44),(13,45),(18,22),(19,51),(24,28),(32,40),(46,62),(48,52),(56,57)],
  [(0,32),(2,34),(3,35),(4,5),(6,7),(9,25),(10,26),(11,43),(12,13),(14,46),(17,19),(18,22),(20,52),(21,53),(24,28),(27,31),(33,37),(36,38),(39,47),(40,44),(42,58),(45,61),(48,50),(49,51),(55,63),(56,57),(60,62)], [1,15,29,30,41]⟩

-- End physical records
def chart (k : Fin 3) : Record := if k.val=0 then chart0 else if k.val=1 then chart1 else chart2

theorem checked (k : Fin 3) : Good (chart k) := by decide +kernel +revert

theorem allPacked (k : Fin 3) (g : Graph) (inc : extendsSeed (chart k) g) :
    packing (board g 7 6 false) 85 :=
  physicalPacking _ g (checked k) inc

theorem noJoins (k : Fin 3) (g : Graph) (inc : extendsSeed (chart k) g)
    (x y z : Mask) : ¬legal (board g 7 6 false) 85 x y z :=
  impossible (pack _ _ (allPacked k g inc)) x y z

private theorem decomp (g : Graph) (d o : Axis)
    (p : (points.map (move o false) ++ points.map (move o true)) =
      (List.range 256).filter (fun x=> !x.testBit d.val)) :
    weight points (bit g d (move o false)) + weight points (bit g d (move o true)) =
    Physical66.direction g d := by
  have add (a b : List Nat) : (a++b).sum = a.sum + b.sum := by
    induction a with
    | nil => simp
    | cons x l ih => simp only [List.cons_append,List.sum_cons,ih];omega
  have eq := congrArg (fun l : List Nat => (l.map (fun a => (on g a d).toNat)).sum) p
  simpa only [Physical66.direction,Transfer63.tot,List.map_append,List.map_map,Function.comp_def,add,weight,bit] using eq

private theorem sumPresence (l : List Nat) (m : Mask) :
    weight l m + (l.filter (fun a=>!(m a))).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h:m a <;> simp [weight,h] at ih ⊢ <;> omega

theorem partialExcludes (k : Fin 3) (g : Graph) (inc : extendsSeed (chart k) g)
    (sq : free g) (light : 85 ≤ Physical66.direction g 6)
    (far : 36 ≤ weight points (bit g 7 (move 6 true))) : False := by
  apply noJoins k g inc (bit g 6 (move 7 false)) (bit g 6 (move 7 true)) (bit g 7 (move 6 true))
  exact ⟨square g sq 7 6 (by decide) false,Frame72.independent g sq _ _ _,
    Frame72.independent g sq _ _ _,Frame72.independent g sq _ _ _,
    (decomp g 6 7 (by decide +kernel)) ▸ light,far⟩

theorem excludes (k : Fin 3) (g : Graph) (inc : extendsSeed (chart k) g)
    (sq : free g) (prof : Paper70.ProfileA g 7)
    (holes : Relabel67.holeCount g 7 6 false = 12) : False := by
  have side := sumPresence points (bit g 7 (move 6 false))
  have eq : Relabel67.addresses 7 6 false = points := by decide +kernel
  have len : points.length = 64 := by decide +kernel
  unfold Relabel67.holeCount at holes
  rw [eq] at holes
  change (List.filter (fun a => !(bit g 7 (move 6 false) a)) points).length = 12 at holes
  have bridge := decomp g 7 6 (by decide +kernel)
  have heavy := prof.1
  have count := prof.2 6 (by decide)
  exact partialExcludes k g inc sq (by omega) (by omega)

#print axioms allPacked
#print axioms excludes
end Exceptional72
