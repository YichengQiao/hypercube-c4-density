import Std

namespace StarPrice66
set_option maxRecDepth 100000
set_option maxHeartbeats 12000000

abbrev Group := Nat × Nat × List (Nat × Int)
abbrev Row := Nat × Nat × Nat × Int
def roots := [0,15,240]
def pop (x : Nat) : Nat := ((List.range 8).filter x.testBit).length
def vs := (List.range 256).filter (fun v => pop v % 2 == 0)
-- A slot is at the low-seven-bit index of its physical even vertex.
def unit (v : Nat) : Nat := 1 <<< (48*(v%128))
def allSites := (vs.map unit).sum
def rootSites := (roots.map unit).sum
def slices := ((List.range 8).map (fun d => ((vs.filter (fun x => x.testBit d)).map unit).sum)).toArray
def sliced (axis mask : Nat) (sites : Nat) (d : Nat) : Nat :=
  if !axis.testBit d then sites
  else if mask.testBit d then sites &&& slices[d]!
  else sites &&& (allSites ^^^ slices[d]!)
def sites (g m base : Nat) : Nat :=
  if g==0 then allSites else
  let fixed := if g==1 then m else 255-m
  (List.range 8).foldl (sliced fixed base) allSites
def triple (d : Nat) := d*(d-1)*(d-2)/6
def entry (g m w : Nat) : Nat :=
  let omitted := pop (m &&& w)
  if g==0 then (omitted==0).toNat else
  if g==1 then ((pop w==2) && (omitted==1)).toNat else
  if g==3 then triple (6-omitted) - (omitted==0).toNat else
  (omitted==0).toNat
def collect (group : Group) : Nat × Nat × Int :=
  let (g,m,terms) := group
  (g,m, terms.foldl (fun s p => s + p.2 * Int.ofNat (sites g m p.1)) 0)
def rootProhibits := ((List.range 256).filter (fun z => pop z==2)).map (fun z =>
  (z, (roots.foldl (fun bits v => bits ||| unit (v ^^^ z)) 0)))
def validSites (w : Nat) :=
  if w==0 then rootSites else
  let forbidden := rootProhibits.foldl (fun s p =>
    if p.1 &&& w == 0 then s ||| p.2 else s) rootSites
  allSites ^^^ forbidden
def words := (List.range 256).filter (fun w => w==0 || pop w==2 || pop w==3)
def scoreWord (items : List (Nat × Nat × Int)) (w : Nat) : Int :=
  items.foldl (fun acc p => acc+p.2.2 * (Int.ofNat (entry p.1 p.2.1 w))) 0
def betaWord (maxima : List Int) : Int :=
  (vs.zip maxima).foldl (fun a vb => a+ vb.2 * Int.ofNat (unit vb.1)) 0
def bias : Nat := 2^46
def guard (u : Int) : Nat := (u.toNat >>> 46) &&& allSites
def test (groups : List Group) (maxima : List Int) : Bool :=
  let items := groups.map collect
  let top := Int.ofNat (bias*allSites) + betaWord maxima
  let flags := words.foldl (fun (acc : Nat × Nat) w =>
    let v := validSites w
    let gap := top - scoreWord items w
    let bad := v &&& (allSites ^^^ guard gap)
    let equal := v &&& guard gap &&& (allSites ^^^ guard (gap-Int.ofNat allSites))
    (acc.1 ||| bad, acc.2 ||| equal)) (0,0)
  flags.1==0 && flags.2==allSites
def flat (groups : List Group) : List Row :=
  groups.flatMap (fun p=> p.2.2.map (fun r=>(p.1,p.2.1,r.1,r.2)))
def validRow (r : Row) :=
  let (g,m,b,w) := r
  decide (m>0 ∧ m<256) &&
  (if g==0 then pop m==1 && b==0 else
   if g==1 then pop m==1 && (b==0 || b==m) else
   (b &&& m)==0 && decide (b<256) &&
   (if g==2 then (pop m==2 || pop m==3) && decide (w≤0) else
    if g==3 then pop m==6 else g==4 && pop m==6 && decide (w≤0)))
def rhsTerm (demands : Array Nat) (loss : List (Nat × Nat)) (r : Row) : Int :=
  let (g,m,b,w) := r
  let a : Nat := if g==0 then (if m==1 then 88 else 85) else
     if g==1 then demands[2*((List.range 8).foldl (fun v d => if m==2^d then d else v) 0)+(b != 0).toNat]! else
     if g==2 then 1 else
     let k := (roots.filter (fun x => (x &&& (255-m))==b)).length
     let l := (loss.contains (m,b)).toNat
     if g==3 then 158-3*((k+1)/2+l) else k+(k%2)+2*l
  w*Int.ofNat a
def numeric (groups : List Group) (demands : Array Nat) (loss : List (Nat × Nat))
    (maxima : List Int) (rhs bound : Int) : Bool :=
  let rows := flat groups
  rows.all validRow && maxima.length==128 && maxima.sum==bound &&
  (rows.map (rhsTerm demands loss)).sum==rhs && decide (bound<rhs) &&
  decide ((rows.map (fun r=>r.2.2.2.natAbs*20)).sum + (maxima.map Int.natAbs).sum + 1 < bias)
def belongs (g m b v : Nat) :=
  if g==0 then true else if g==1 then (v &&& m)==b else (v &&& (255-m))==b
def direct (groups : List Group) (v w : Nat) : Int :=
  (groups.map (fun p => Int.ofNat (entry p.1 p.2.1 w) *
    ((p.2.2.filter (fun x => belongs p.1 p.2.1 x.1 v)).map Prod.snd).sum)).sum
def allowed (v w : Nat) : Bool :=
  if roots.contains v then w==0 else
    (pop w==2 || pop w==3) && roots.all (fun x=>pop (v ^^^ x)!=2 || ((v ^^^ x) &&& w)!=0)
def directMax (groups : List Group) (v : Nat) : Int :=
  ((words.filter (allowed v)).map (direct groups v)).foldl max (-100000000000)
theorem weak_duality {α : Type} (l : List α) (score upper : α → Int) (rhs : Int)
    (site : ∀ v∈l, score v ≤ upper v) (need : rhs ≤ (l.map score).sum)
    (gap : (l.map upper).sum < rhs) : False := by
  suffices (l.map score).sum ≤ (l.map upper).sum by omega
  clear need gap
  induction l with
  | nil => simp
  | cons a tail ih =>
    have h := site a (by simp)
    have t := ih (fun v h => site v (List.mem_cons_of_mem a h))
    simp only [List.map_cons,List.sum_cons]; omega
end StarPrice66
