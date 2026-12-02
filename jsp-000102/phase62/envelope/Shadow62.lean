import MonoRank61

namespace Shadow62
open MonoRank61
set_option maxRecDepth 20000
set_option maxHeartbeats 3600000

def triples : List V := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112]
def fours : List V := [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60,71,75,77,78,83,85,86,89,90,92,99,101,102,105,106,108,113,114,116,120]
def n3 (D : V→Bool) := (triples.filter D).length
def n4 (D : V→Bool) := (fours.filter D).length

private def small := pts.filter (fun v=>decide (r v≤2))
private def large := pts.filter (fun v=>decide (5≤r v))

private theorem groups : pts.Perm (small++triples++fours++large) := by decide
private theorem known : (∀x∈triples,r x=3) ∧ (∀x∈fours,r x=4) ∧ fours.Nodup ∧ small.length=29 ∧
    (small.map (fun x=>f (r x))).sum=252 := by decide

private def ct (l : List V) (s : V→Bool) := (l.filter s).length
private def under (y x : V) := decide (sub x y)
private def shared (a b : V→Bool) := fun x=>a x && b x
private def cover (Y : List V) (x : V) := Y.any (fun y=>under y x)

private theorem own : ∀y∈fours, ct triples (under y)=4 := by decide
private theorem common : ∀y∈fours,∀z∈fours,y≠z → ct triples (shared (under y) (under z))≤1 := by decide

private theorem consCt (v : V) (l : List V) (s : V→Bool) :
    ct (v::l) s=(s v).toNat+ct l s := by
  cases h : s v <;> simp [ct,List.filter_cons,h,Nat.add_comm]

private theorem monotone (l : List V) (a b : V→Bool) (h : ∀x,a x=true→b x=true) : ct l a≤ct l b := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x l ih =>
    have h0:=h x
    rw [consCt,consCt]
    cases ha:a x <;> cases hb:b x <;> simp_all <;> omega

private theorem unionCount (l : List V) (a b : V→Bool) :
    ct l (fun x=>a x || b x)+ct l (shared a b)=ct l a+ct l b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [consCt,consCt,consCt,consCt]
    have bit : ∀i j : Bool,(i||j).toNat+(i&&j).toNat=i.toNat+j.toNat := by decide
    have hh:=bit (a x) (b x)
    unfold shared at *
    omega

private theorem overlap (l : List V) (a : V→Bool) (ys : List V)
    (h : ∀y∈ys,ct l (shared a (under y))≤1) : ct l (shared a (cover ys))≤ys.length := by
  induction ys with
  | nil =>
    have : l.filter (shared a (cover []))=[] := List.filter_eq_nil_iff.mpr (by simp [shared,cover])
    simp [ct,this]
  | cons y ys ih =>
    have first:=h y (by simp)
    have rest:=ih (fun z hz=>h z (by simp [hz]))
    have same : shared a (cover (y::ys)) = fun x=>(shared a (under y) x) || (shared a (cover ys) x) := by
      funext x
      simp only [shared,cover,List.any_cons]
      cases a x <;> rfl
    have combine:=unionCount l (shared a (under y)) (shared a (cover ys))
    rw [same];simp only [List.length_cons]
    omega

private def lb (n : Nat) := if n=0 then 0 else if n=1 then 4 else if n=2 then 7 else if n=3 then 9 else 10

private theorem pooled (l : List V) (nd : l.Nodup) (mem : ∀y∈l,y∈fours) (short : l.length≤4) :
    lb l.length ≤ ct triples (cover l) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    have mm:=mem a (by simp)
    have nn:=List.nodup_cons.mp nd
    have len : l.length<4 := by simp only [List.length_cons] at short;omega
    have prev:=ih nn.2 (fun z hz=>mem z (by simp [hz])) (by omega)
    have ov:=overlap triples (under a) l (by
      intro z hz
      apply common a mm z (mem z (by simp [hz]))
      exact fun eq=>nn.1 (eq ▸ hz))
    have first:=own a mm
    have inc:=unionCount triples (under a) (cover l)
    have congr : cover (a::l)=(fun x=>under a x || cover l x) := by rfl
    rw [congr]
    change lb (l.length+1)≤_
    have arith : lb (l.length+1)+l.length=4+lb l.length := by
      have tab : ∀v : Fin 4, lb (v.val+1)+v.val=4+lb v.val := by decide
      exact tab ⟨l.length,len⟩
    omega

private theorem branch (D : V→Bool) (d : Downset D) (k : Nat) (k4 : k≤4) (hk : k≤n4 D) :
    lb k≤n3 D := by
  let L:=(fours.filter D).take k
  have hm : ∀y∈L,y∈fours ∧ D y=true := by
    intro y hy
    exact List.mem_filter.mp (List.take_sublist k _ |>.subset hy)
  have hl : L.length=k := by
    change (fours.filter D).length≥k at hk
    simpa only [L,List.length_take] using Nat.min_eq_left hk
  have nd := (List.take_sublist k (fours.filter D)).nodup (List.filter_sublist.nodup known.2.2.1)
  have bor:=pooled L nd (fun y hy=>(hm y hy).1) (by omega)
  rw [hl] at bor
  apply Nat.le_trans bor
  apply monotone
  intro x hx
  obtain ⟨y,hy,hh⟩:=List.any_eq_true.mp hx
  exact d x y (hm y hy).2 (of_decide_eq_true hh)

theorem shadow (D : V→Bool) (down : Downset D) :
    (2≤n4 D → 7≤n3 D) ∧ (3≤n4 D → 9≤n3 D) ∧ (4≤n4 D → 10≤n3 D) := by
  exact ⟨branch D down 2 (by decide),branch D down 3 (by decide),branch D down 4 (by decide)⟩

private theorem sumConst {l : List V} (a : Int) (hh : ∀x∈l,f (r x)=a) :
    (l.map (fun x=>f (r x))).sum=a*l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have eq:=hh x (by simp)
    have tail:=ih (fun z hz=>hh z (by simp [hz]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add,Int.mul_one]
    omega

private theorem intAppend (l k : List Int) : (l++k).sum=l.sum+k.sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.cons_append,List.sum_cons,ih];omega

private theorem intPerm {l k : List Int} (p : l.Perm k) : l.sum=k.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons];omega
  | swap _ _ _ => simp only [List.sum_cons];omega
  | trans _ _ a b => exact a.trans b

theorem inventory (D : V→Bool) (down : Downset D) (low : ∀x,r x≤2→D x=true)
    (bound : size D≤43) :
    size D=29+n3 D+n4 D ∧ score D=252-3*(n3 D:Int)-9*(n4 D:Int) := by
  have larger:=no_high D down low bound
  have sl : small.filter D=small := List.filter_eq_self.mpr (by
    intro x hx;exact low x (of_decide_eq_true (List.mem_filter.mp hx).2))
  have lg : large.filter D=[] := List.filter_eq_nil_iff.mpr (by
    intro x hx;have hh:=larger x (of_decide_eq_true (List.mem_filter.mp hx).2);simp [hh])
  have pq:=groups.filter D
  simp only [List.filter_append,sl,lg,List.append_nil] at pq
  have vals:=intPerm (pq.map (fun x=>f (r x)))
  have len:=pq.length_eq
  simp only [List.length_append,known.2.2.2.1] at len
  simp only [List.map_append,intAppend,known.2.2.2.2] at vals
  have a:=sumConst (l:=triples.filter D) (-3) (by
    intro x hx;rw [known.1 x (List.mem_filter.mp hx).1];rfl)
  have b:=sumConst (l:=fours.filter D) (-9) (by
    intro x hx;rw [known.2.1 x (List.mem_filter.mp hx).1];rfl)
  unfold size score n3 n4
  omega

theorem scoreIdentity (D : V→Bool) (down : Downset D) (low : ∀x,r x≤2→D x=true)
    (bound : size D≤43) : score D=252-3*((size D:Int)-29)-6*(n4 D:Int) := by
  have h:=inventory D down low bound
  omega

theorem bound42 (D : V→Bool) (down : Downset D) (low : ∀x,r x≤2→D x=true)
    (bound : size D≤42) : 195≤score D := by
  have h:=inventory D down low (by omega)
  have sh:=shadow D down
  omega

theorem bound43 (D : V→Bool) (down : Downset D) (low : ∀x,r x≤2→D x=true)
    (bound : size D≤43) : 186≤score D := by
  have h:=inventory D down low bound
  have sh:=shadow D down
  omega

#print axioms shadow
#print axioms inventory
#print axioms scoreIdentity
#print axioms bound42
#print axioms bound43
end Shadow62
