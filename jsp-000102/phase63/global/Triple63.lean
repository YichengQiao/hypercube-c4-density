import Parity63
namespace Triple63
open Full62 Lift62 Parity63
set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

def classBit (x y z : Bool) : Nat := if y=z then (if x=y then 0 else 1) else (if x=z then 2 else 3)
def classes (x y z : Nat) (i : Axis) := classBit (x.testBit i.val) (y.testBit i.val) (z.testBit i.val)
def hit (p : Pair) (a b : Bool) (x : Nat) : Nat :=
  ((x.testBit p.1.val == a) && (x.testBit p.2.val == b)).toNat
def roots (g : Graph) (b : Bool) := (shore b).filter (complete g)
private theorem filterMark (l : List Nat) (g : Graph) (p : Pair) (a b : Bool) :
   total (cell l p a b) (h g)=total (l.filter (complete g)) (hit p a b) := by
  induction l with
  |nil=>rfl
  |cons x t ih=>
    cases hi : ((x.testBit p.1.val == a) && (x.testBit p.2.val == b)) <;> cases hh : complete g x <;>
      simp [cell,List.filter_cons,hi,hh,total,h,hit] at ih ⊢ <;> omega

def atom (k : Nat) (v : Axis→Nat) (i : Axis) := (decide (v i=k)).toNat
def cross (f g : Axis→Nat) (p : Pair) := f p.1*g p.2+f p.2*g p.1
def distinctTypes (s t : Nat) := (decide (s≠0 ∧ t≠0 ∧ s≠t)).toNat
private theorem pairGeom (x y z : Nat) (p : Pair) :
  atPair (fun a b=>(hit p a b x+hit p a b y+hit p a b z)%2) =
  1+2*distinctTypes (classes x y z p.1) (classes x y z p.2) := by
  unfold atPair hit classes
  cases x.testBit p.1.val <;> cases x.testBit p.2.val <;> cases y.testBit p.1.val <;>
    cases y.testBit p.2.val <;> cases z.testBit p.1.val <;> cases z.testBit p.2.val <;> decide

private theorem pairProd (f g : Axis→Nat) :
    total axes (fun i=>f i*g i)+total pairs (cross f g)=total axes f * total axes g := by
  have sym : total axes (fun i=>total axes (fun j=>f i*g j)) =
      total axes (fun i=>f i*g i)+total pairs (cross f g) := by
    have ax : axes=[0,1,2,3,4,5,6,7] := by decide
    have ps : pairs=[(0,1),(0,2),(0,3),(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(1,6),(1,7),(2,3),(2,4),(2,5),(2,6),(2,7),(3,4),(3,5),(3,6),(3,7),(4,5),(4,6),(4,7),(5,6),(5,7),(6,7)] := by decide
    simp only [ax,ps,cross,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega
  rw [←sym]
  calc _ = total axes (fun i=>f i*total axes g) := totalCong axes _ _ (fun i _=>scale axes (f i) g)
       _ = _ := by simpa only [Nat.mul_comm] using scale axes (total axes g) f

private theorem noDiag (v : Axis→Nat) (j k : Nat) (ne : j≠k) :
    total pairs (cross (atom j v) (atom k v))=total axes (atom j v)*total axes (atom k v) := by
  have z:=totalCong axes (fun i=>atom j v i*atom k v i) (fun _=>0) (by
    intro i _;by_cases h:v i=j
    · simp [atom,h,ne]
    · simp [atom,h])
  have t:=pairProd (atom j v) (atom k v);rw [z,const] at t;omega

def typeCount (x y z k : Nat) := total axes (atom k (classes x y z))
theorem oddFormula (g : Graph) (b : Bool) (x y z : Nat) (rs : roots g b=[x,y,z]) :
    let n:=typeCount x y z
    oddCount g b=28+2*(n 1*n 2+n 1*n 3+n 2*n 3) := by
  let v:=classes x y z
  have three (p : Pair) (a c : Bool) : marked g b p a c=hit p a c x+hit p a c y+hit p a c z := by
    unfold marked;rw [filterMark];change total (roots g b) _=_
    rw [rs];simp [total];omega
  have bits (p : Pair) : distinctTypes (v p.1) (v p.2)=
      cross (atom 1 v) (atom 2 v) p+cross (atom 1 v) (atom 3 v) p+cross (atom 2 v) (atom 3 v) p := by
    dsimp only [v,classes,atom,cross]
    cases x.testBit p.1.val <;> cases x.testBit p.2.val <;> cases y.testBit p.1.val <;>
      cases y.testBit p.2.val <;> cases z.testBit p.1.val <;> cases z.testBit p.2.val <;> decide
  have eq:=totalCong pairs (fun p=>atPair (fun a c=>marked g b p a c%2))
    (fun p=>1+2*(cross (atom 1 v) (atom 2 v) p+cross (atom 1 v) (atom 3 v) p+cross (atom 2 v) (atom 3 v) p)) (by
      intro p _;simp only [three];rw [pairGeom];exact congrArg (fun z=>1+2*z) (bits p))
  have np : pairs.length=28 := by decide
  rw [add,const,np,scale,add,add,noDiag v 1 2 (by decide),noDiag v 1 3 (by decide),noDiag v 2 3 (by decide)] at eq
  exact eq

def distance (v w : Nat) := total axes (fun i=>(decide (v.testBit i.val≠w.testBit i.val)).toNat)
private theorem distances (x y z : Nat) :
    distance x y=typeCount x y z 1+typeCount x y z 2 ∧
    distance x z=typeCount x y z 1+typeCount x y z 3 ∧
    distance y z=typeCount x y z 2+typeCount x y z 3 := by
  dsimp only [typeCount,distance]
  repeat rw [←add]
  exact ⟨totalCong _ _ _ (by intro i _;unfold atom classes;cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;> decide),
    totalCong _ _ _ (by intro i _;unfold atom classes;cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;> decide),
    totalCong _ _ _ (by intro i _;unfold atom classes;cases x.testBit i.val <;> cases y.testBit i.val <;> cases z.testBit i.val <;> decide)⟩

private theorem counts (x y z k : Nat) : typeCount x y z k < 9 := by
  have q:=totalLe axes (atom k (classes x y z)) (fun _=>1) (fun i _=>Bool.toNat_le _)
  rw [const,axesLen] at q;unfold typeCount;omega
private theorem numerics (a b c : Fin 9) (ab : 4≤a.val+b.val) (ac : 4≤a.val+c.val) (bc : 4≤b.val+c.val) :
    52≤28+2*(a.val*b.val+a.val*c.val+b.val*c.val) ∧
    (28+2*(a.val*b.val+a.val*c.val+b.val*c.val)≤54→
      a.val+b.val=4 ∧ a.val+c.val=4 ∧ b.val+c.val=4) := by decide +revert +kernel

/-- The physical parity geometry, with the ordinary minimum-separation premise explicit. -/
theorem threeGeometry (g : Graph) (b : Bool) (x y z : Nat) (rs : roots g b=[x,y,z])
    (xy : 4≤distance x y) (xz : 4≤distance x z) (yz : 4≤distance y z) :
    52≤oddCount g b ∧
    (oddCount g b≤54 → distance x y=4 ∧ distance x z=4 ∧ distance y z=4) := by
  have d:=distances x y z
  rw [d.1] at xy;rw [d.2.1] at xz;rw [d.2.2] at yz
  have number:=numerics ⟨_,counts x y z 1⟩ ⟨_,counts x y z 2⟩ ⟨_,counts x y z 3⟩ xy xz yz
  rw [oddFormula g b x y z rs,d.1,d.2.1,d.2.2]
  exact number
#print axioms oddFormula
#print axioms threeGeometry

private theorem xorParity (x y : Nat) : parity (x^^^y) = (parity x ^^ parity y) := by
  have fold (l : List Axis) (u v : Bool) :
    l.foldl (fun b i=>b ^^ (x^^^y).testBit i.val) (u^^v) =
     (l.foldl (fun b i=>b ^^ x.testBit i.val) u ^^ l.foldl (fun b i=>b ^^ y.testBit i.val) v) := by
    induction l generalizing u v with
    |nil=>rfl
    |cons i l ih=>
      simp only [List.foldl_cons,Nat.testBit_xor]
      have e : (u^^v ^^ (x.testBit i.val ^^ y.testBit i.val))=
          ((u ^^ x.testBit i.val) ^^ (v ^^ y.testBit i.val)) := by
        cases u <;> cases v <;> cases x.testBit i.val <;> cases y.testBit i.val <;> decide
      rw [e]
      simpa only [Nat.testBit_xor] using ih (u ^^ x.testBit i.val) (v ^^ y.testBit i.val)
  exact fold axes false false

private def wt (x : Nat) := total axes (fun i=>(x.testBit i.val).toNat)
private theorem shortWords (m : Fin 256) (pe : parity m.val=false) (d : wt m.val≤3) :
    m.val=0 ∨ pairs.any (fun p=>decide (p.1≠p.2 ∧ m.val=2^p.1.val ^^^ 2^p.2.val))=true := by decide +revert +kernel
private theorem oneBit (k : Axis) : 2^k.val<256 := by decide +revert +kernel

/-- Two distinct full vertices on one actual shore are at cube distance at least four. -/
theorem separated (g : Graph) (sq : free g) (b : Bool) (x y : Nat)
    (hx : x∈roots g b) (hy : y∈roots g b) (ne : x≠y) : 4≤distance x y := by
  have X:=List.mem_filter.mp hx;have Y:=List.mem_filter.mp hy
  have sx:=List.mem_filter.mp X.1;have sy:=List.mem_filter.mp Y.1
  have bx:=List.mem_range.mp sx.1;have byb:=List.mem_range.mp sy.1
  have px : parity x=b := beq_iff_eq.mp sx.2;have py : parity y=b := beq_iff_eq.mp sy.2
  have par : parity (x^^^y)=false := by rw [xorParity,px,py];cases b <;> rfl
  have wd : wt (x^^^y)=distance x y := totalCong axes _ _ (by
    intro i _;rw [Nat.testBit_xor];cases x.testBit i.val <;> cases y.testBit i.val <;> decide)
  by_cases done_ : 4≤distance x y
  · exact done_
  exfalso
  have w : x^^^y<256 := Nat.xor_lt_two_pow (n:=8) bx byb
  obtain z|zz:=shortWords ⟨x^^^y,w⟩ par (by change wt (x^^^y)≤3;omega)
  · change x^^^y=0 at z
    have e:=congrArg (fun k=>x^^^k) z
    exact ne (by simpa [←Nat.xor_assoc] using e.symm)
  · obtain ⟨⟨i,j⟩,_,hh⟩:=List.any_eq_true.mp zz
    obtain ⟨ij,z⟩:=of_decide_eq_true hh
    change x^^^y=2^i.val ^^^ 2^j.val at z
    have e:=congrArg (fun k=>x^^^k) z
    have zy : step (step x i) j=y := by simpa [step,←Nat.xor_assoc] using e.symm
    have zx : step (step x i) i=x := by simp [step,Nat.xor_assoc]
    have bound : step x i<256 := Nat.xor_lt_two_pow (n:=8) bx (oneBit i)
    exact no_shared_neighbor g sq (step x i) bound i j ij (by rw [zx];exact X.2) (by rw [zy];exact Y.2)

def four (g : Graph) (x : Nat) := (decide (deg g x=4)).toNat
def exceptional (g : Graph) (x : Nat) := (decide (deg g x≤3 ∨ deg g x=7)).toNat
private theorem localCount (l : List Nat) (g : Graph) :
    total l (h g)=(l.filter (complete g)).length := by
  induction l with
  |nil=>rfl
  |cons x xs ih=>cases t : complete g x <;> simp [total,List.filter_cons,h,t] at ih ⊢ <;> omega
private theorem pointPrice (g : Graph) (x : Nat) :
    354*h g x+54*four g x+90*exceptional g x≤price (deg g x) := by
  cases hh : complete g x with
  |true=>simp [fullDeg g x hh,h,hh,four,exceptional,price]
  |false=>
    have u:=totalLe axes (fun i=>(on g x i).toNat) (fun _=>1) (fun _ _=>Bool.toNat_le _)
    rw [const,axesLen] at u
    have t (i : Fin 9) : 54*(decide (i.val=4)).toNat+90*(decide (i.val≤3 ∨ i.val=7)).toNat≤price i.val := by
      decide +revert +kernel
    simpa [h,hh,four,exceptional] using (t ⟨deg g x,by change deg g x≤8 at u;omega⟩)

/-- Full physical conclusion for a shore with exactly the listed three full vertices. -/
theorem physicalThree (g : Graph) (sq : free g) (b : Bool) (edges : total (shore b) (deg g)=683)
    (six : SixBound g b) (x y z : Nat) (rs : roots g b=[x,y,z]) :
    total (shore b) (exceptional g)=0 ∧ total (shore b) (four g)≤1 ∧
    (0<total (shore b) (four g) → distance x y=4 ∧ distance x z=4 ∧ distance y z=4) := by
  have nd : (roots g b).Nodup :=
    (List.nodup_range.filter _).filter _
  rw [rs] at nd
  simp at nd
  have geom:=threeGeometry g b x y z rs
    (separated g sq b x y (rs ▸ by simp) (rs ▸ by simp) nd.1.1)
    (separated g sq b x z (rs ▸ by simp) (rs ▸ by simp) nd.1.2)
    (separated g sq b y z (rs ▸ by simp) (rs ▸ by simp) nd.2)
  have tot:=totalLe (shore b) _ _ (fun x _=>pointPrice g x)
  rw [add,add,scale,scale,scale,localCount] at tot
  have len : (roots g b).length=3 := by rw [rs];rfl
  change ((shore b).filter (complete g)).length=3 at len
  rw [len] at tot
  have bound:=graphPrice g b edges six
  refine ⟨by omega,by omega,fun f=>geom.2 (by omega)⟩
#print axioms separated
#print axioms physicalThree

theorem threeFullCount (g : Graph) (sq : free g) (b : Bool) (edges : total (shore b) (deg g)=683)
    (six : SixBound g b) (three : fullCount g b=3) :
    ∃ x y z, roots g b=[x,y,z] ∧ total (shore b) (exceptional g)=0 ∧
      total (shore b) (four g)≤1 ∧
      (0<total (shore b) (four g) → distance x y=4 ∧ distance x z=4 ∧ distance y z=4) := by
  have len: (roots g b).length=3 := (localCount (shore b) g).symm.trans three
  have rep (l : List Nat) (size_ : l.length=3) : ∃ x y z, l=[x,y,z] := by
    cases l with
    |nil=>simp at size_
    |cons x rest=>cases rest with
      |nil=>simp at size_
      |cons y rest=>cases rest with
        |nil=>simp at size_
        |cons z rest=>cases rest with
          |nil=>exact ⟨x,y,z,rfl⟩
          |cons v rest=>simp at size_
  obtain ⟨x,y,z,rs⟩:=rep (roots g b) len
  exact ⟨x,y,z,rs,physicalThree g sq b edges six x y z rs⟩
#print axioms threeFullCount
end Triple63
