import Std
-- Parity and the cost of a chosen direction in the eight-cube.

-- phase75/Core75.lean
section

namespace Core75

set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
abbrev Axis := Fin 8
abbrev Graph := Nat → Bool
def axes := List.finRange 8
def step (x : Nat) (a : Axis) := x ^^^ 2^a.val
def addr (x : Nat) (a : Axis) := 8*min x (step x a)+a.val
def on (g : Graph) (x : Nat) (a : Axis) := g (addr x a)
def free (g : Graph) : Prop := ∀ x<256, ∀ i j : Axis, i≠j →
  ¬(on g x i=true ∧ on g x j=true ∧ on g (step x i) j=true ∧ on g (step x j) i=true)
def total (xs : List α) (f : α→Nat) := (xs.map f).sum
def deg (g : Graph) (x : Nat) := total axes fun i=>(on g x i).toNat
theorem totalCong (l : List α) (f g : α→Nat) (eq : ∀ x∈l,f x=g x) :
    total l f=total l g := congrArg List.sum (List.map_congr_left eq)
theorem totalLe (l : List α) (f g : α→Nat) (le : ∀ x∈l,f x≤g x) :
    total l f≤total l g := by
  induction l with
  | nil=>exact Nat.le_refl _
  | cons x xs ih=>
    have a:=le x (by simp); have b:=ih (fun r hr=>le r (by simp [hr]))
    change f x+total xs f≤g x+total xs g
    omega
theorem add (l : List α) (f g : α→Nat) :
    total l (fun x=>f x+g x)=total l f+total l g := by
  induction l with
  | nil=>rfl
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons] at ih ⊢;omega
theorem scale (l : List α) (a : Nat) (f : α→Nat) :
    total l (fun x=>a*f x)=a*total l f := by
  induction l with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons,Nat.mul_add] at ih ⊢;omega
theorem const (l : List α) (a : Nat) : total l (fun _=>a)=l.length*a := by
  induction l with
  | nil=>simp [total]
  | cons x xs ih=>simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at ih ⊢;omega
theorem swapTotals (l : List α) (m : List β) (f : α→β→Nat) :
    total l (fun x=>total m (f x))=total m (fun y=>total l (fun x=>f x y)) := by
  induction l with
  | nil=>change 0=total m (fun _=>0);simp [const]
  | cons a t ih=>
    change total m (f a)+total t _=total m (fun y=> f a y+total t (fun x=>f x y))
    rw [add,ih]

def V:=List.range 256
def edgeCount (g : Graph) := total axes fun i=>
  total (V.filter (fun x=> !x.testBit i.val)) (fun x=>(on g x i).toNat)

theorem twice (x : Nat) (i : Axis) : step (step x i) i=x := by
  simp [step,Nat.xor_assoc]
theorem commute (x : Nat) (a b : Axis) : step (step x a) b=step (step x b) a := by
  simp only [step,Nat.xor_assoc]; rw [Nat.xor_comm (2^a.val)]
theorem small (x : Nat) (k : Axis) (hx : x∈V) : step x k∈V := by
  have t : ∀ k : Axis, 2^k.val < 2^8 :=by decide +kernel
  have u : x<2^8:=by simpa [V] using hx
  exact List.mem_range.mpr (Nat.xor_lt_two_pow u (t k))
theorem same (g : Graph) (x : Nat) (k : Axis) : on g (step x k) k=on g x k:=by
  simp [on,addr,twice,Nat.min_comm]
theorem pick (l : List α) [DecidableEq α] (nd : l.Nodup) (x : α) (f : α→Nat) :
    total l (fun y=>if y=x then f y else 0) = if x∈l then f x else 0 :=by
  induction l with
  | nil=>simp [total]
  | cons a l ih=>
    have z:=List.nodup_cons.mp nd
    change (if a=x then f a else 0)+total l _=_
    rw [ih z.2]
    by_cases e:a=x
    · subst a;simp [z.1]
    · simp [e,Ne.symm e]

theorem repeatSum (f : Nat→Nat) (a : Axis) :
    total V (fun x=>f (step x a))=total V f:=by
  have hit (x y : Nat) : (y=step x a)=(x=step y a):=by
    apply propext
    constructor <;> intro e <;> rw [e,twice]
  let F:=fun x y=>if y=step x a then f y else 0
  have p : total V (fun x=>total V (F x))=total V (fun x=>f (step x a)):=by
    apply totalCong;intro x hx
    unfold F
    rw [pick V List.nodup_range,if_pos (small x a hx)]
  rw [←p,swapTotals]
  apply totalCong;intro y hy
  have eq : (fun x=>F x y)=(fun x=>if x=step y a then f y else 0):=by
    funext x; unfold F; simp only [hit x y]
  rw [eq,pick V List.nodup_range,if_pos (small y a hy)]

theorem filtered (xs : List α) (p : α→Bool) (f : α→Nat) :
    total (xs.filter p) f=total xs (fun x=>if p x then f x else 0) :=by
  induction xs with
  | nil=>rfl
  | cons a l ih=>cases h:p a <;> simp [total,h] at * <;> omega

theorem handshake (g : Graph) : total V (deg g)=2*edgeCount g:=by
  unfold edgeCount deg
  rw [swapTotals,←scale]
  apply totalCong;intro k _
  rw [filtered]
  let f:=fun x=>if !x.testBit k.val then (on g x k).toNat else 0
  change _=2*total V f
  have a:=repeatSum f k
  have z : total V (fun x=>(on g x k).toNat)=total V f+total V (fun x=>f (step x k)):=by
    rw [←add];apply totalCong;intro x _
    have e:(step x k).testBit k.val= !(x.testBit k.val):=by
      simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
    cases b:x.testBit k.val <;> simp [f,b,e,same]
  omega
end Core75
end

-- phase85/q5/Rect85.lean
section
namespace Rect85
-- Counting lemmas from Thin69.
def endpoints : List (Nat × Nat) → List Nat
  | [] => []
  | p :: ps => p.1 :: p.2 :: endpoints ps

def count (s : Nat → Bool) (v : List Nat) : Nat :=
  (v.map fun x => (s x).toNat).sum

theorem count_perm (s : Nat → Bool) {u v : List Nat} (h : u.Perm v) :
    count s u = count s v := by
  induction h with
  | nil => rfl
  | cons x h ih => simp [count] at *; omega
  | swap x y l => simp [count]; omega
  | trans h k ih ik => exact ih.trans ik

theorem count_le (s : Nat → Bool) (u : List Nat) : count s u ≤ u.length := by
  induction u with
  | nil => simp [count]
  | cons x u ih => cases h : s x <;> simp [count, h] at * <;> omega

theorem match_charge (s : Nat → Bool) (ps : List (Nat × Nat)) (rest : List Nat)
    (indep : ∀ p ∈ ps, ¬ (s p.1 = true ∧ s p.2 = true)) :
    count s (endpoints ps ++ rest) ≤ ps.length + rest.length := by
  induction ps with
  | nil => simpa [endpoints] using count_le s rest
  | cons p ps ih =>
    have here := indep p (by simp)
    have bound := ih (fun q h => indep q (by simp [h]))
    cases h : s p.1 <;> cases k : s p.2 <;>
      simp [endpoints, count, h, k] at * <;> omega

theorem full (s : Nat → Bool) (v : List Nat) (h : v.length ≤ count s v) :
    ∀ x ∈ v, s x = true := by
  induction v with
  | nil => simp
  | cons a v ih =>
    have bound := count_le s v
    cases ha : s a
    · simp [count,ha] at h bound
      omega
    · have under : v.length ≤ count s v := by simp [count,ha] at *; omega
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact ih under x hx

/-- A partition by disjoint conflict edges proves the upper bound.
    Equality forces every exposed site, for any such partition. -/
theorem exposed (s : Nat → Bool) (sites rest : List Nat) (ps : List (Nat × Nat))
    (h : (endpoints ps ++ rest).Perm sites)
    (indep : ∀ p ∈ ps, ¬ (s p.1 = true ∧ s p.2 = true)) :
    count s sites ≤ ps.length + rest.length ∧
    (ps.length + rest.length ≤ count s sites → ∀ x ∈ rest, s x = true) := by
  rw [← count_perm s h]
  refine ⟨match_charge s ps rest indep, ?_⟩
  intro sat
  have bound := match_charge s ps [] indep
  apply full s rest
  have cat (u v : List Nat) : (u ++ v).sum = u.sum+v.sum := by
    induction u with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_assoc]
  simp [count, cat] at *
  omega

/-- Force only when the whole quota group is saturated. -/
theorem saturated (s : Nat → Bool) (sites rest : List Nat) (ps : List (Nat × Nat))
    (h : (endpoints ps ++ rest).Perm sites)
    (indep : ∀ p ∈ ps, ¬ (s p.1 = true ∧ s p.2 = true))
    (quota other cap : Nat)
    (total : quota ≤ other + count s sites) (upper : other ≤ cap)
    (tight : cap + ps.length + rest.length ≤ quota) :
    ∀ x ∈ rest, s x = true := by
  apply (exposed s sites rest ps h indep).2
  omega

/-- A forbidden rectangle must have an omission outside the forced set. -/
theorem branch (s f : Nat → Bool) (rect : List Nat)
    (forced : ∀ x ∈ rect, f x = true → s x = true)
    (conflict : ¬ (∀ x ∈ rect, s x = true)) :
    ∃ x ∈ rect, f x = false ∧ s x = false := by
  induction rect with
  | nil => simp at conflict
  | cons x r ih =>
    cases e : s x
    · have n : f x = false := by
        cases u : f x
        · rfl
        · have v := forced x (by simp) u
          simp [e] at v
      exact ⟨x, by simp, n, e⟩
    · have q : ¬ (∀ y ∈ r, s y = true) := by
        intro a
        apply conflict
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact e
        · exact a y hy
      obtain ⟨y, hy, fy, sy⟩ := ih (fun z a => forced z (by simp [a])) q
      exact ⟨y, by simp [hy], fy, sy⟩


def first (x : Fin 64) := (17102867562262475934 : Nat).testBit x.val
def second (x : Fin 64) := (17102867562265621662 : Nat).testBit x.val
def conflict (h : Fin 64 → Bool) (outer : Nat → Bool) (x : Fin 64) : Prop :=
  h x = true ∧ outer x.val = true ∧ outer (x.val+64) = true

set_option maxRecDepth 9000
set_option maxHeartbeats 4000000
theorem oneSite : ∀ x : Fin 64, first x = true → second x ≠ true → x = 20 := by
  decide +kernel

/-- The horizontal sheets coincide. The premise about the first marking
    expresses its previously established exclusion for the given near facet. -/
theorem compulsory (h : Fin 64 → Bool) (outer : Nat → Bool)
    (noFirst : ∃ x, first x = true ∧ conflict h outer x)
    (valid : ∀ x, second x = true → ¬conflict h outer x) :
    h 20 = true ∧ outer 20 = true ∧ outer 84 = true := by
  obtain ⟨x, f, c⟩ := noFirst
  have k := oneSite x f (fun e => valid x e c)
  subst x
  exact c


def closedJ (x : Fin 64) := (13687982909391633085 : Nat).testBit x.val
def openJ (x : Fin 64) := (13687982909391632061 : Nat).testBit x.val
def blockedJ (j : Fin 64 → Bool) (outer : Nat → Bool) (x : Fin 64) : Prop :=
  j x = true ∧ outer (2*x.val) = true ∧ outer (2*x.val+1) = true

theorem oneJ : ∀ x : Fin 64, closedJ x = true → openJ x ≠ true → x = 11 := by
  decide +kernel

theorem compulsoryJ (j : Fin 64 → Bool) (outer : Nat → Bool)
    (noClosed : ∃ x, closedJ x = true ∧ blockedJ j outer x)
    (valid : ∀ x, openJ x = true → ¬blockedJ j outer x) :
    j 11 = true ∧ outer 22 = true ∧ outer 23 = true := by
  obtain ⟨x, f, c⟩ := noClosed
  have k := oneJ x f (fun e => valid x e c)
  subst x
  exact c

end Rect85

end

-- phase85/Layers85.lean
section
namespace Layers85
open Core75
def internal (g:Graph)(i:Axis):Prop:=∀x<256,∀a b:Axis,a≠i→b≠i→a≠b→
    ¬(on g x a=true ∧ on g x b=true ∧ on g (step x a) b=true ∧ on g (step x b) a=true)
def common (g:Graph)(i:Axis)(x:Nat)(j:Axis):Prop:=
    on g x j=true ∧ on g (step x i) j=true
def joined (g:Graph)(i:Axis)(x:Nat)(j:Axis):Prop:=
    on g x i=true ∧ on g (step x j) i=true
def independent (g:Graph)(i:Axis):Prop:=∀x<256,∀j:Axis,j≠i→common g i x j→¬joined g i x j

theorem split (g:Graph)(i:Axis):free g ↔ internal g i ∧ independent g i:=by
  constructor
  · intro h
    exact ⟨fun x hx a b _ _ n=>h x hx a b n,fun x hx j n p q=>
      h x hx i j (Ne.symm n) ⟨q.1,p.1,p.2,q.2⟩⟩
  rintro ⟨s,t⟩ x hx a b n u
  by_cases e:a=i
  · subst a
    exact t x hx b (Ne.symm n) ⟨u.2.1,u.2.2.1⟩ ⟨u.1,u.2.2.2⟩
  by_cases f:b=i
  · subst b
    exact t x hx a n ⟨u.1,u.2.2.2⟩ ⟨u.2.1,u.2.2.1⟩
  exact s x hx a b e f n u

theorem transfer (g h:Graph)(i:Axis)(ok:free g)(s:internal h i)(no:¬free h)
    (sameJoins:∀x<256,∀j:Axis,j≠i→joined h i x j→joined g i x j):
    ∃x,x<256 ∧ ∃j:Axis,j≠i ∧ common h i x j ∧ ¬common g i x j ∧ joined g i x j:=by
  apply Classical.byContradiction;intro reject
  apply no
  apply (split _ i).mpr
  refine ⟨s,?_⟩
  intro x hx j n p q
  have z:=sameJoins x hx j n q
  have t:=((split _ i).mp ok).2 x hx j n
  exact reject ⟨x,hx,j,n,p,fun w=>t w z,z⟩
open Rect85
def sites (i:Axis):=V.filter (fun x=> !x.testBit i.val)
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
theorem siteCount : ∀i:Axis,(sites i).length=128:=by decide +kernel
theorem ends (ps:List (Nat × Nat)):(endpoints ps).length=2*ps.length:=by
  induction ps with
  | nil=>rfl
  | cons _ _ ih=>simp only [endpoints,List.length_cons,ih];omega
def actual (g:Graph)(i:Axis)(ps:List (Nat × Nat)):=∀p∈ps,
  p.1<256 ∧ ∃j:Axis,j≠i ∧ p.2=step p.1 j ∧ common g i p.1 j
theorem fortyThree (g:Graph)(i:Axis)(ok:free g)
    (number:85≤count (fun x=>on g x i) (sites i))
    (ps:List (Nat × Nat))(rest:List Nat)
    (partition:(endpoints ps++rest).Perm (sites i))(pairs:actual g i ps):
    ps.length≤43 ∧ (ps.length=43→∀x∈rest,on g x i=true):=by
  have sz:=partition.length_eq
  rw [List.length_append,ends,siteCount]at sz
  have a:∀p∈ps,¬(on g p.1 i=true ∧ on g p.2 i=true):=by
    intro p hp
    obtain ⟨b,j,n,v,m⟩:=pairs p hp
    rw [v]
    exact ((split g i).mp ok).2 p.1 b j n m
  obtain ⟨x,y⟩:=exposed (fun r=>on g r i) _ _ _ partition a
  exact ⟨by omega,fun h=>y (by omega)⟩
end Layers85
end

-- phase86/Masks86.lean
section
namespace Masks86
abbrev Group := Nat × List (Nat × Nat)
def mask (c : Fin 4) := 48455914953040459369954920525866968956909424045821204018766013278709285874226528221746070047584215018559706711186847637261811324026880 <<< c.val
def groups : List Group := [
  (221776458385663576351154643556040006456856936464456374796912256861178879773952383743068174216916147450112640434610788869735775629473469, [(21, 222486261827358504955206717587180635884936664355752583840155899633816222828750623902566407664878807182105573822556947469504267913000637),
     (22, 223196065269053433559258791618321265313016392247048792883399542406453565883548864062064641112841466914098505972563066783892485297403581),
     (35, 222486261827358504955206717587180635884936664355752583840155899633816222828750623902566407664878807182105575060496986754884542812124861),
     (36, 223196065269053433559258791618321265313016392247048792883399542406453565883548864062064641112841466914098507210503106069272760196527805)]),
  (223196065269012117561209401080886770606264344057059031930901912109175521859298803688315049109327723721631766821296641403889921150153405, [(49, 223196065269053433559258791618321265313016392247048307223587179685380812409003454050267318568441798047284249026599615854641485110048445),
     (50, 223196065269177381553406963230624749433272536817016133101642982413996684058117405136124126945784021024241695642508539206896176989730493),
     (67, 223196065269053433559258791618321265313016392247048307223587179685380812409003454050267318568441798047284249026599615854641485110049469),
     (68, 223196065269177381553406963230624749433272536817016133101642982413996684058117405136124126945784021024241695642508539206896176989731517)]),
  (715999887044778489246135581370940068483907209964450907159608594181305380914334486376479734120143881080668042042216581288353546800853693, [(4, 715999887044819805244184971908374563190659258154440182452293861757510671464039136738432003579257955406320524247519555739105110760748733),
     (5, 715999887044943753238333143520678047310915402724408008330349664486126543113153087824288811956600178383277970863428479091359802640430781),
     (15, 715999887044819805244184971908374563190659258154440182452293861757510671464039136738432003579257955406320524247519555739105110760749757),
     (16, 715999887044943753238333143520678047310915402724408008330349664486126543113153087824288811956600178383277970863428479091359802640431805)]),
  (677466652431101595902905320515885173687246604025559001856378424443765320833574339121627616333579835917600064839687953746472355030889149, [(53, 677466652431142911900954711053319668393998652215548277149063692019970611383278989483579885792693910243252547044990928197223918990784189),
     (54, 677466652431266859895102882665623152514254796785516103027119494748586483032392940569436694170036133220209993660899851549478610870466237),
     (71, 677466652431142911900954711053319668393998652215548277149063692019970611383278989483579885792693910243252547044990928197223918990785213),
     (72, 677466652431266859895102882665623152514254796785516103027119494748586483032392940569436694170036133220209993660899851549478610870467261)]),
  (677465913740719830927510907687643373657918633564696839378152270435970985281516680476384302749984602829233109295931663880824423276475069, [(0, 677465913740761146925560298225077868364670681754686114670837538012176275831221330838336572209098677154885591501234638331575987236370109),
     (1, 677465913740885094919708469837381352484926826324653940548893340740792147480335281924193380586440900131843038117143561683830679116052157),
     (11, 677465913740761146925560298225077868364670681754686114670837538012176275831221330838336572209098677154885591501234638331575987236371133),
     (12, 677465913740885094919708469837381352484926826324653940548893340740792147480335281924193380586440900131843038117143561683830679116053181)]),
  (673218914528588489632328787143518446188955513061046401346832408458236546617299257962082880714205944791185423816132891395530263978571453, [(27, 673928717970283418236380861174659075617035240952342610390076051230873889672097498121581114162168604523178357204079049995298756262098621),
     (28, 674638521411978346840432935205799705045114968843638819433319694003511232726895738281079347610131264255171289354085169309686973646501565),
     (41, 673928717970283418236380861174659075617035240952342610390076051230873889672097498121581114162168604523178358442019089280679031161222845),
     (42, 674638521411978346840432935205799705045114968843638819433319694003511232726895738281079347610131264255171290592025208595067248545625789)]),
  (676047045547753054692850562991038409537839196432956344722388769195768678748227919176380741441168259646080938453002101212318209510209213, [(23, 676756848989447983296902637022179038965918924324252553765632411968406021803026159335878974889130919378073871840948259812086701793736381),
     (24, 677466652431142911900954711053319668393998652215548762808876054741043364857824399495377208337093579110066803990954379126474919178139325),
     (37, 676756848989447983296902637022179038965918924324252553765632411968406021803026159335878974889130919378073873078888299097466976692860605),
     (38, 677466652431142911900954711053319668393998652215548762808876054741043364857824399495377208337093579110066805228894418411855194077263549)]),
  (221778726037456524453348445334040339411419686097585795790894995887339972311114836201256910063979624509368457689993652995226754276128475, [(59, 222488529479151453057400519365180968839499413988882004834138638659977315365913076360755143511942284241361391077939811594995246559655643),
     (60, 223198332920846381661452593396321598267579141880178213877382281432614658420711316520253376959904943973354323227945930909383463944058587),
     (63, 222488529479151453057400519365180968839499413988882004834138638659977315365913076360755143511942284241361392315879850880375521458779867),
     (64, 223198332920846381661452593396321598267579141880178213877382281432614658420711316520253376959904943973354324465885970194763738843182811)]),
  (676047045547752409130380890957165698032719618901373473116315154918264658001732062006961480972456918868021363347985703056748382452709053, [(25, 676756848989447337734432964988306327460799346792669682159558797690902001056530302166459714420419578600014296735931861656516874736236221),
     (26, 677466652431142266338485039019446956888879074683965891202802440463539344111328542325957947868382238332007228885937980970905092120639165),
     (39, 676756848989447337734432964988306327460799346792669682159558797690902001056530302166459714420419578600014297973871900941897149635360445),
     (40, 677466652431142266338485039019446956888879074683965891202802440463539344111328542325957947868382238332007230123878020256285367019763389)]),
  (677465913740719185365041235653770662152799056033113967772078656158466964535020823306965042281273262051173534190915265725254596218974909, [(2, 677465913740760501363090626191205156859551104223103243064763923734672255084725473668917311740387336376826016396218240176006160178869949),
     (3, 677465913740884449357238797803508640979807248793071068942819726463288126733839424754774120117729559353783463012127163528260852058551997),
     (13, 677465913740760501363090626191205156859551104223103243064763923734672255084725473668917311740387336376826016396218240176006160178870973),
     (14, 677465913740884449357238797803508640979807248793071068942819726463288126733839424754774120117729559353783463012127163528260852058553021)]),
  (721474586822946457113504988065344644438053012439996778911522497774921601698623832860354486174911810807081143315979613153390311594522331, [(61, 722184390264641385717557062096485273866132740331292987954766140547558944753422073019852719622874470539074076703925771753158803878049499),
     (62, 722894193706336314321609136127625903294212468222589196998009783320196287808220313179350953070837130271067008853931891067547021262452443),
     (65, 722184390264641385717557062096485273866132740331292987954766140547558944753422073019852719622874470539074077941865811038539078777173723),
     (66, 722894193706336314321609136127625903294212468222589196998009783320196287808220313179350953070837130271067010091871930352927296161576667)]),
  (677466652431100950340435648482012462182127026493976130250304810166261300087078481952208355864868495139540489734671555590902527973388989, [(55, 677466652431142266338485039019446956888879074683965405542990077742466590636783132314160625323982569465192971939974530041654091933284029),
     (56, 677466652431266214332633210631750441009135219253933231421045880471082462285897083400017433701324792442150418555883453393908783812966077),
     (73, 677466652431142266338485039019446956888879074683965405542990077742466590636783132314160625323982569465192971939974530041654091933285053),
     (74, 677466652431266214332633210631750441009135219253933231421045880471082462285897083400017433701324792442150418555883453393908783812967101)]),
  (698761700021110517192734891216462181624533832575533813654596850850137757406638928201421668269495946241160435456385263016961724968859325, [(31, 699471503462805445796786965247602811052613560466830022697840493622775100461437168360919901717458605973153368844331421616730217252386493),
     (32, 700181306904500374400839039278743440480693288358126231741084136395412443516235408520418135165421265705146300994337540931118434636789437),
     (45, 699471503462805445796786965247602811052613560466830022697840493622775100461437168360919901717458605973153370082271460902110492151510717),
     (46, 700181306904500374400839039278743440480693288358126231741084136395412443516235408520418135165421265705146302232277580216498709535913661)]),
  (721475134445253647106320599967222818156212486173127284926656307763467512278612016650157773825738259874011856738571139014728800230962877, [(33, 722184937886948575710372673998363447584292214064423493969899950536104855333410256809656007273700919606004790126517297614497292514490045),
     (34, 722894741328643504314424748029504077012371941955719703013143593308742198388208496969154240721663579337997722276523416928885509898892989),
     (47, 722184937886948575710372673998363447584292214064423493969899950536104855333410256809656007273700919606004791364457336899877567413614269),
     (48, 722894741328643504314424748029504077012371941955719703013143593308742198388208496969154240721663579337997723514463456214265784798017213)]),
  (698694880272247289087888939436724328230106399875586469137123888219226798596296148127405318499440413576685008768579287585243786224596669, [(29, 699404683713942217691941013467864957658186127766882678180367530991864141651094388286903551947403073308677942156525446185012278508123837),
     (30, 700114487155637146295993087499005587086265855658178887223611173764501484705892628446401785395365733040670874306531565499400495892526781),
     (43, 699404683713942217691941013467864957658186127766882678180367530991864141651094388286903551947403073308677943394465485470392553407248061),
     (44, 700114487155637146295993087499005587086265855658178887223611173764501484705892628446401785395365733040670875544471604784780770791651005)]),
  (722895394726898636098734539148390694935382772189839828011811126897043240190982687683826809184204542794234915590540091850824239164551869, [(9, 722895394726939952096783929685825189642134820379829103304496394473248530740687338045779078643318617119887397795843066301575803124446909),
     (10, 722895394727063900090932101298128673762390964949796929182552197201864402389801289131635887020660840096844844411751989653830495004128957),
     (19, 722895394726939952096783929685825189642134820379829103304496394473248530740687338045779078643318617119887397795843066301575803124447933),
     (20, 722895394727063900090932101298128673762390964949796929182552197201864402389801289131635887020660840096844844411751989653830495004129981)]),
  (722894741328602188316375357492069582305619893765729942060645963011464154363958436595404648718149836145530983125256991548882945751642813, [(57, 722894741328643504314424748029504077012371941955719217353331230587669444913663086957356918177263910471183465330559965999634509711537853),
     (58, 722894741328767452308572919641807561132628086525687043231387033316285316562777038043213726554606133448140911946468889351889201591219901),
     (75, 722894741328643504314424748029504077012371941955719217353331230587669444913663086957356918177263910471183465330559965999634509711538877),
     (76, 722894741328767452308572919641807561132628086525687043231387033316285316562777038043213726554606133448140911946468889351889201591220925)]),
  (722895421631215456819021638674225362380478955375843922052616155133252541934875351613492222335513107558829379694797648627456153717961405, [(7, 722895421631256772817071029211659857087231003565833197345301422709457832484580001975444491794627181884481861900100623078207717677856445),
     (8, 722895421631380720811219200823963341207487148135801023223357225438073704133693953061301300171969404861439308516009546430462409557538493),
     (17, 722895421631256772817071029211659857087231003565833197345301422709457832484580001975444491794627181884481861900100623078207717677857469),
     (18, 722895421631380720811219200823963341207487148135801023223357225438073704133693953061301300171969404861439308516009546430462409557539517)]),
  (688933892422136998409993976773234664032270882755568847263689890030678165468842322649175423588404730312287983892202048893193096164931261, [(6, 688933892422136998409993976773234664032270882755568847263689890030678165468842322649175423588404730312287983892202048893193096164931261)]),
  (673887293664338902263818743782785938028808607379327329820158298068313657104825528748082817967950677898844525160409494449235188200764093, [(51, 673887293664380218261868134320220432735560655569316605112843565644518947654530179110035087427064752224497007365712468899986752160659133),
     (52, 673887293664504166256016305932523916855816800139284430990899368373134819303644130195891895804406975201454453981621392252241444040341181),
     (69, 673887293664380218261868134320220432735560655569316605112843565644518947654530179110035087427064752224497007365712468899986752160660157),
     (70, 673887293664504166256016305932523916855816800139284430990899368373134819303644130195891895804406975201454453981621392252241444040342205)])]
end Masks86
end

-- phase86/Groups86.lean
section
namespace Groups86
open Masks86
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def tests (g:Group):Bool:=
   g.2.all (fun m=>(m.2 &&& g.1)==g.1) &&
   (List.finRange 4).all (fun c=>g.2.any (fun m=>(g.1 &&& mask c)==(m.2 &&& mask c)))
theorem alignment : groups.all tests = true := by decide +kernel
def ids:=groups.flatMap fun g=>g.2.map Prod.fst
theorem covered : ids.Nodup ∧ ids.length=77 ∧ ∀i:Fin 77,i.val∈ids:=by decide +kernel
def loc (c:Fin 4)(t:Fin 80):=128+4*t.val+c.val
theorem membership : ∀c:Fin 4,∀t:Fin 80,(mask c).testBit (loc c t)=true:=by decide +kernel

theorem inclusion (g:Group)(hg:g∈groups)(m:Nat×Nat)(hm:m∈g.2)(k:Nat)
    (yes:g.1.testBit k=true):m.2.testBit k=true:=by
  have t:=List.all_eq_true.mp alignment g hg
  have h:=(Bool.and_eq_true_iff.mp t).1
  have p:=eq_of_beq (List.all_eq_true.mp h m hm)
  have h:=congrArg (fun v:Nat=>v.testBit k) p
  simpa only [Nat.testBit_and,yes,Bool.and_true] using h

def cell (word:Nat)(c:Fin 4)(t:Fin 80):=word.testBit (loc c t)
theorem chamber (g:Group)(hg:g∈groups)(c:Fin 4):
    ∃m∈g.2,cell g.1 c=cell m.2 c:=by
  have t:=List.all_eq_true.mp alignment g hg
  have h:=(Bool.and_eq_true_iff.mp t).2
  have j:∀i:Fin 4,i∈List.finRange 4:=by decide +kernel
  obtain ⟨m,hm,e⟩:=List.any_eq_true.mp (List.all_eq_true.mp h c (j c))
  refine ⟨m,hm,?_⟩
  funext u
  have s:=congrArg (fun v:Nat=>v.testBit (loc c u)) (eq_of_beq e)
  simpa only [cell,Nat.testBit_and,membership,Bool.and_true] using s
open Core75
def slice (x i:Nat):=x%2^i+(x/2^(i+1))*2^i
def withFar (rest:Graph)(m:Nat):Graph:=fun e=>
  let d:=e%8
  let x:=e/8
  if x≥128 ∧ d≠7 then m.testBit (64*d+slice (x%128) d) else rest e
def lower (d:Fin 7)(k:Fin 64):=k.val%2^d.val + (k.val/2^d.val)*2^(d.val+1)
def emb (d:Fin 7):Axis:=⟨d.val,by omega⟩
theorem slots:∀ d:Fin 7,∀k:Fin 64,
    let e:=addr (128+lower d k) (emb d)
    e%8=d.val ∧ e/8≥128 ∧ slice (e/8%128) (e%8)=k.val:=by decide +kernel
theorem physical (rest:Graph)(m:Nat)(d:Fin 7)(k:Fin 64):
    on (withFar rest m) (128+lower d k) (emb d)=m.testBit (64*d.val+k.val):=by
  obtain ⟨a,b,c⟩:=slots d k
  unfold on withFar;dsimp only
  rw [if_pos ⟨b,by omega⟩,c,a]
def channel (t:Fin 80):Fin 7:=⟨2+t.val/16,by omega⟩
def internalSite (c:Fin 4)(t:Fin 80):Fin 64:=⟨4*(t.val%16)+c.val,by omega⟩
theorem physicalChamber (rest:Graph)(m:Nat)(c:Fin 4)(t:Fin 80):
    let d:=channel t
    let k:=internalSite c t
    lower d k%4=c.val ∧
     on (withFar rest m) (128+lower d k) (emb d)=cell m c t:=by
  have test:∀u:Fin 4,∀v:Fin 80,lower (channel v) (internalSite u v)%4=u.val ∧
       64*(channel v).val+(internalSite u v).val=loc u v:=by decide +kernel
  obtain ⟨a,b⟩:=test c t
  dsimp only
  refine ⟨a,?_⟩
  rw [physical,b];rfl
def codes (g:Graph)(m:Nat):=∀d:Fin 7,∀k:Fin 64,
   on g (128+lower d k) (emb d)=m.testBit (64*d.val+k.val)
def toDir (d:Axis):Fin 7:=⟨d.val%7,by omega⟩
def toSlot (e:Nat):Fin 64:=⟨slice (e/8%128) (e%8)%64,by omega⟩
theorem reverse:∀x:Fin 256,∀d:Axis,
    let e:=addr x d
    e/8≥128 ∧ e%8≠7 → e=addr (128+lower (toDir d) (toSlot e)) (emb (toDir d)):=by decide +kernel
theorem reconstruct (g:Graph)(m:Nat)(h:codes g m)(x:Nat)(hx:x<256)(d:Axis):
    on (withFar g m) x d=on g x d:=by
  by_cases e:(addr x d)/8≥128 ∧ (addr x d)%8≠7
  · let a:=toDir d
    let k:=toSlot (addr x d)
    have t:addr x d=addr (128+lower a k) (emb a):=reverse ⟨x,hx⟩ d e
    unfold on;rw [t];exact (physical g m a k).trans (h a k).symm
  unfold on withFar;dsimp only;rw [if_neg e]
theorem project (g:Group)(hg:g∈groups)(m:Nat×Nat)(hm:m∈g.2)(rest:Graph)
    (ok:free (withFar rest m.2)):free (withFar rest g.1):=by
  have keep(e:Nat):withFar rest g.1 e=true→withFar rest m.2 e=true:=by
    unfold withFar;dsimp only;split
    · exact inclusion _ hg m hm _
    · exact id
  intro x hx a b n u
  exact ok x hx a b n ⟨keep _ u.1,keep _ u.2.1,keep _ u.2.2.1,keep _ u.2.2.2⟩
theorem cheap (g:Group)(hg:g∈groups)(c:Fin 4)
    (cost:(Fin 80→Bool)→Nat)(bound:Nat)
    (valid:∀m∈g.2,bound≤cost (cell m.2 c)):bound≤cost (cell g.1 c):=by
  obtain ⟨m,h,u⟩:=chamber _ hg c
  rw [u];exact valid m h
theorem exclusion (g:Group)(hg:g∈groups)(admissible:Nat→Graph→Prop)
    (no:∀rest,(∃m∈g.2,admissible m.1 rest)→¬free (withFar rest g.1)):
    ∀m∈g.2,∀rest,admissible m.1 rest→¬free (withFar rest m.2):=by
  intro m hm rest h ok
  exact no rest ⟨m,hm,h⟩ (project _ hg _ hm rest ok)
theorem actual (G:Graph)(g:Group)(hg:g∈groups)(m:Nat×Nat)(hm:m∈g.2)
    (h:codes G m.2)(ok:free G):free (withFar G g.1):=by
  apply project g hg m hm
  intro x hx a b n u
  have t:∀x:Fin 256,∀i:Axis,step x i<256:=by decide +kernel
  rw [reconstruct _ _ h x hx,reconstruct _ _ h x hx,
      reconstruct _ _ h _ (t ⟨x,hx⟩ a),reconstruct _ _ h _ (t ⟨x,hx⟩ b)]at u
  exact ok x hx a b n u
end Groups86
end

-- phase86/Facet86.lean
section
namespace Facet86
open Core75 Masks86 Groups86
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def size (g:Graph)(d:Fin 7):=total (List.finRange 64)
    fun y=>(on g (lower d y) (emb d)).toNat
def joins (g:Graph):=total (List.range 128) fun x=>(on g x (7:Axis)).toNat
def near (g:Graph):=(List.finRange 7).map (size g)=[38,40,41,41,43,43,51] ∧ joins g=85

theorem keep (G:Graph)(w:Nat)(x:Nat)(p:x<128)(d:Axis):
    on (withFar G w) x d=on G x d:=by
  have x0:=Nat.min_le_left x (step x d)
  have e:addr x d/8<128:=by unfold addr; omega
  unfold on withFar;dsimp only
  rw [if_neg (by omega)]

theorem preserve (G:Graph)(w:Nat):near (withFar G w)↔near G:=by
  have t:∀d:Fin 7,∀y:Fin 64,lower d y<128:=by decide +kernel
  have a:size (withFar G w)=size G:=by
    funext d
    apply totalCong
    intro x _
    rw [keep _ _ _ (t _ _) _]
  have b:joins (withFar G w)=joins G:=by
    apply totalCong
    intro x hx
    rw [keep _ _ _ (List.mem_range.mp hx) _]
  unfold near;rw [a,b]

def recognized (G:Graph)(g:Group):=∃m∈g.2,codes G m.2
def direct (g:Group):=∀G,near G→recognized G g→¬free G
def reduced (g:Group)(quota:Nat→Graph→Prop):=
  ∀G,near G→(∃m∈g.2,quota m.1 G)→near (withFar G g.1) → ¬free (withFar G g.1)
theorem coveredGroup (g:Group)(h:g∈groups)(quota:Nat→Graph→Prop)
    (necessary:∀m∈g.2,∀G,near G→codes G m.2→free G→quota m.1 G)
    (tested:reduced g quota):direct g:=by
  intro G n a f
  obtain ⟨m,hm,k⟩:=a
  exact tested G n ⟨m,hm,necessary m hm G n k f⟩ ((preserve _ _).mpr n) (actual G g h m hm k f)

theorem residual (G:Graph)(n:near G)(f:free G)(atlas:∃g∈groups,recognized G g)
    (done:Group→Prop)(h:∀g∈groups,done g→direct g):
    ∃g∈groups,recognized G g ∧ ¬done g:=by
  obtain ⟨g,hg,y⟩:=atlas
  exact ⟨g,hg,y,fun z=>h g hg z G n y f⟩
theorem excluded (G:Graph)(f:free G)(atlas:near G→∃g∈groups,recognized G g)
    (tests:∀g∈groups,direct g):¬near G:=by
  intro n
  obtain ⟨g,h,y⟩:=atlas n
  exact tests _ h G n y f
structure Move (g h:Graph) where
    point:Nat→Nat
    dim:Axis→Axis
    inj:∀a b,dim a=dim b→a=b
    inside:∀x<256,point x<256
    commutes:∀x<256,∀i:Axis,point (step x i)=step (point x) (dim i)
    edges:∀x<256,∀i:Axis,on h x i=on g (point x) (dim i)
    quotas:near g→near h
theorem moveFree (G H:Graph)(m:Move G H)(f:free G):free H:=by
  intro x hx a b n w
  have k:∀x:Fin 256,∀j:Axis,step x j<256:=by decide +kernel
  rw [m.edges x hx,m.edges x hx,m.edges _ (k ⟨x,hx⟩ a),m.edges _ (k ⟨x,hx⟩ b),
      m.commutes x hx,m.commutes x hx]at w
  exact f _ (m.inside x hx) _ _ (fun y=>n (m.inj a b y)) w
def reaches (G:Graph)(g:Group):=∃H, Nonempty (Move G H) ∧ recognized H g
theorem orbit (G:Graph)(n:near G)(f:free G)(atlas:∃g∈groups,reaches G g)
    (done:Group→Prop)(h:∀g∈groups,done g→direct g):
    ∃g∈groups,reaches G g ∧ ¬done g:=by
  obtain ⟨g,hg,t⟩:=atlas
  refine ⟨g,hg,t,?_⟩
  intro q
  obtain ⟨H,⟨m⟩,a⟩:=t
  exact h g hg q H (m.quotas n) a (moveFree G H m f)
theorem retry (g:Group)(h:g∈groups)(qo:Nat→Graph→Prop)
    (need:∀m∈g.2,∀G,near G→codes G m.2→free G→qo m.1 G)
    (test:∀G,near (withFar G g.1)→free (withFar G g.1)→∀m∈g.2,
                     qo m.1 G→¬free (withFar G m.2)):direct g:=by
  intro G n a f
  obtain ⟨m,hg,k⟩:=a
  apply test G ((preserve _ _).mpr n) (actual _ _ h _ hg k f) m hg (need m hg G n k f)
  intro x hx i j e u
  have t:∀x:Fin 256,∀d:Axis,step x d<256:=by decide +kernel
  rw [reconstruct _ _ k x hx,reconstruct _ _ k x hx,reconstruct _ _ k _ (t ⟨x,hx⟩ i),
      reconstruct _ _ k _ (t ⟨x,hx⟩ j)]at u
  exact f x hx i j e u
theorem forbidden (G:Graph)(f:free G)(atlas:near G→∃g∈groups,reaches G g)
    (tests:∀g∈groups,direct g):¬near G:=by
  intro n
  obtain ⟨_,_,_,w⟩:=orbit G n f (atlas n) (fun _=>True) (fun g h _=>tests g h)
  exact w True.intro
end Facet86
end

-- phase87/Swap87.lean
section
namespace Swap87
open Core75 Groups86 Facet86
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
def point (x:Nat):=if x.testBit 1 == x.testBit 2 then x else x ^^^ 6
def axis (i:Nat):=if i=1 then 2 else if i=2 then 1 else i
def dir (i:Axis):Axis:=⟨axis i.val,by unfold axis;split <;> (try split) <;> omega⟩
def act (e:Nat):=8*point (e/8)+axis (e%8)
def swap (g:Graph):Graph:=fun e=>g (act e)
theorem geometry:∀x:Fin 256,∀i:Axis,
  point x.val<256 ∧ step x.val i<256 ∧
  point (step x.val i)=step (point x.val) (dir i) ∧
  act (addr x.val i)=addr (point x.val) (dir i) := by decide +kernel
theorem pointTwo:∀x:Fin 256,point (point x.val)=x.val:=by decide +kernel
theorem dirTwo:∀i:Axis, dir (dir i)=i:=by decide +kernel
theorem edge (g:Graph)(x:Nat)(h:x<256)(i:Axis):
    on (swap g) x i=on g (point x) (dir i):=by
  exact congrArg g (geometry ⟨x,h⟩ i).2.2.2
theorem involution (g:Graph)(x:Nat)(h:x<256)(i:Axis):
    on (swap (swap g)) x i=on g x i:=by
  rw [edge _ _ h,edge _ _ (geometry ⟨x,h⟩ i).1,pointTwo ⟨x,h⟩,dirTwo]
theorem freeSwap (g:Graph)(f:free g):free (swap g):=by
  intro x hx i j h q
  have a:=geometry ⟨x,hx⟩ i
  have b:=geometry ⟨x,hx⟩ j
  rw [edge _ _ hx,edge _ _ hx,edge _ _ a.2.1,edge _ _ b.2.1,a.2.2.1,b.2.2.1]at q
  apply f _ a.1 _ _ _ q
  intro e
  exact h ((dirTwo i).symm.trans ((congrArg dir e).trans (dirTwo j)))
def col (i:Fin 7):Fin 7:=⟨axis i.val,by unfold axis;split <;> (try split) <;> omega⟩
def slot (d:Fin 7)(y:Fin 64):Fin 64:=
   ⟨slice (point (lower d y)) (col d).val %64,by omega⟩
theorem column:∀d:Fin 7,∀y:Fin 64, lower d y<128 ∧
  point (128+lower d y)=128+lower (col d) (slot d y) ∧
  point (lower d y)=lower (col d) (slot d y) ∧
  dir (emb d)=emb (col d):=by decide +kernel
theorem far (g:Graph)(m:Nat)(h:codes g m)(d:Fin 7)(y:Fin 64):
  on (swap g) (128+lower d y) (emb d)=m.testBit (64*(col d).val+(slot d y).val):=by
  obtain ⟨a,b,_,c⟩:=column d y
  rw [edge _ _ (by omega),b,c,h]
theorem sumPerm {x y:List Nat}(h:x.Perm y):x.sum=y.sum:=by
  induction h with
  | nil=>rfl
  | cons _ _ ih=>simp only [List.sum_cons,ih]
  | swap _ _ _=>simp only [List.sum_cons];omega
  | trans _ _ ih it=>exact ih.trans it
theorem reindex (xs:List α)(p:α→α)(h:(xs.map p).Perm xs)(f:α→Nat):
   total xs (fun i=>f (p i))=total xs f:=by
  simpa only [List.map_map,Function.comp_def,total] using sumPerm (h.map f)
theorem columns:∀d:Fin 7,((List.finRange 64).map (slot d)).Perm (List.finRange 64):=by decide +kernel
theorem sites:((List.range 128).map point).Perm (List.range 128):=by decide +kernel
theorem count (g:Graph)(d:Fin 7):size (swap g) d=size g (col d):=by
  unfold size
  rw [←reindex _ _ (columns d) (fun y=>(on g (lower (col d) y) (emb (col d))).toNat)]
  apply totalCong
  intro y _
  obtain ⟨a,_,b,c⟩:=column d y
  rw [edge _ _ (by omega),b,c]
theorem joinCount (g:Graph):joins (swap g)=joins g:=by
  unfold joins
  rw [←reindex _ _ sites (fun y=>(on g y (7:Axis)).toNat)]
  apply totalCong
  intro y h
  have a:=List.mem_range.mp h
  rw [edge _ _ (by omega)]
  rfl
end Swap87
end

-- phase87/Views87.lean
section
namespace Views87
open Core75 Groups86 Facet86 Swap87
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
def target (third:Bool):Fin 7→Nat:=fun i=>
  ([38,40,40,if third then 42 else 41,43,if third then 43 else 44,51]:List Nat)[i.val]!
def matched (third:Bool)(g:Graph):=size g=target third ∧ joins g=85
def view (turn:Bool)(g:Graph):=if turn then swap g else g
theorem both (third turn:Bool)(g:Graph)(h:matched third g)(f:free g):
   matched third (view turn g) ∧ free (view turn g):=by
  cases turn
  · exact ⟨h,f⟩
  change matched third (swap g) ∧ free (swap g)
  refine ⟨⟨?_,(joinCount g).trans h.2⟩,freeSwap g f⟩
  funext d
  rw [Swap87.count,h.1]
  have t:∀b:Bool,∀i:Fin 7,target b (col i)=target b i:=by decide +kernel
  exact t third d
def number (turn:Bool)(d:Fin 7)(y:Fin 64):=
 if turn then 64*(col d).val+(slot d y).val else 64*d.val+y.val
theorem bits (turn:Bool)(g:Graph)(m:Nat)(h:codes g m)(d:Fin 7)(y:Fin 64):
  on (view turn g) (128+lower d y) (emb d)=m.testBit (number turn d y):=by
  cases turn
  · exact h _ _
  exact far _ _ h _ _
def sub (turn:Bool)(m base:Nat):=∀d:Fin 7,∀y:Fin 64,
  base.testBit (64*d.val+y.val)=true → m.testBit (number turn d y)=true
theorem project (third turn:Bool)(g:Graph)(m base:Nat)
    (n:matched third g)(f:free g)(h:codes g m)(s:sub turn m base):
    let r:=withFar (view turn g) base
    matched third r ∧ free r:=by
  obtain ⟨a,b⟩:=both third turn g n f
  dsimp only
  have inc (x:Nat)(hx:x<256)(d:Axis)(u:on (withFar (view turn g) base) x d=true):
      on (view turn g) x d=true:=by
    by_cases t:(addr x d)/8≥128 ∧ (addr x d)%8≠7
    · let i:=toDir d
      let y:=toSlot (addr x d)
      have z:addr x d=addr (128+lower i y) (emb i):=reverse ⟨x,hx⟩ d t
      unfold on at u ⊢
      rw [z]at u ⊢
      exact (bits turn g _ h _ _).trans (s i y ((physical _ _ i y).symm.trans u))
    unfold on withFar at u
    dsimp only at u
    rw [if_neg t]at u
    exact u
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [←a.1]
    funext d
    apply totalCong
    intro y _
    rw [keep _ _ _ (column d y).1]
  · rw [←a.2]
    apply totalCong
    intro x hx
    rw [keep _ _ _ (List.mem_range.mp hx)]
  intro x hx i j ne u
  exact b x hx i j ne ⟨inc x hx i u.1,inc x hx j u.2.1,
    inc _ (geometry ⟨x,hx⟩ i).2.1 j u.2.2.1,inc _ (geometry ⟨x,hx⟩ j).2.1 i u.2.2.2⟩

def survives (third:Bool)(m:Nat):=∃g,matched third g ∧ free g ∧ codes g m
theorem prune (third:Bool)(m:Nat)(choose:Graph→Bool)
    (root:Graph→Nat)(quota:Graph→Graph→Prop)
    (need:∀g,matched third g→free g→codes g m→
      sub (choose g) m (root g) ∧ quota g (withFar (view (choose g) g) (root g)))
    (test:∀g r,quota g r→matched third r→¬free r):¬survives third m:=by
  intro ⟨g,n,f,h⟩
  obtain ⟨s,q⟩:=need g n f h
  obtain ⟨a,b⟩:=project third _ _ _ _ n f h s
  exact test _ _ q a b

theorem residual (third:Bool)(g:Graph)(n:matched third g)(f:free g)
    (masks:List Nat)(closed:Nat→Prop)
    (atlas:matched third g→free g→∃h,Nonempty (Move g h) ∧ matched third h ∧
       ∃m∈masks,codes h m)
    (tests:∀m∈masks,closed m→¬survives third m):
    ∃m∈masks,survives third m ∧ ¬closed m:=by
  obtain ⟨h,⟨s⟩,q,m,hm,u⟩:=atlas n f
  have w:survives third m:=⟨h,q,moveFree _ _ s f,u⟩
  exact ⟨m,hm,w,fun t=>tests m hm t w⟩
end Views87
end

-- phase88/Roots88.lean
section
namespace Roots88
open Masks86
set_option maxRecDepth 24000
def row4:List Group:=[
  (662181687907117213126561202734441958971130647019584152389209529093638905705976860828177274153810255576265702029020748329171435745288182,[(0,662182381074540743330276097337987994742056506128852996343353321713534061006808369555789076302380964168510731359559354313644256337436662),(1,662184460576811333941420781148626102054834083456659528205784699573219521972789223775006356283185542273194304402967575366323128068055030),(2,662182381074540743330276097337987994742056506128852996343353321713534085689376729373879708626918702528768306100597338817342206566572022)]),
  (286029637728288510736120934903087109609300003175231405330637954520369136039265349110064667388510539936851244362837400636939193768861367,[(3,286029637728288510736120934903087109609300003175231405330637954520369137684769906431270709543479722494201749345573266270519057117470391),(8,286029637728288510736120934903087109609300003175231405330637954520369162367338266249361341868017460854459324086611250774217007346605751)]),
  (626033230950080992714289356038187652883487369394594851669728432482462297576116566287814051215382460107556554430484331237096941923720887,[(4,626033230950080992714289356038187652883487369394594851669728432482462299221621123609020093370351642664907059413220196870676805272329911),(9,626033230950080992714289356038187652883487369394594851669728432482462323904189483427110725694889381025164634154258181374374755501465271)]),
  (602601972733799075321831333927832282826301791397317155244911978023700462623648715408834218418459866847480569345167544338595807754051255,[(5,602601972733799075321831333927832282826301791397317155244911978023700464269153272730040260573429049404831074327903409972175671102660279),(10,602601972733799075321831333927832282826301791397317155244911978023700488951721632548130892897966787765088649068941394475873621331795639)]),
  (611120350355294735752062606221921423033622343915658479989629120896629004458966639892719266841257200200952387805385356825236076452765367,[(6,611120350355295381314532127949068837013415344668627062416077328202507213769310332375830813206525040169641212822579081434608932988247735),(7,611123123024988856566922184636105566117325780352733855806204291376209620725779002839548348970632486897880990179332183862387768775532215),(11,611120350355295381314532127949068837013415344668627062416077328202507238451878692193921445531062778529898787563617065938306883217383095)]),
  (577229862595706455453941207326255893565649331384110111506368496136308044876933451615791179353918086185686997498820962615445221587918838,[(12,577229862595706455453941207326255893565649331384110111506368496136308044876933451615791179376218831384217620640356680888093583093899254),(15,577229862595706455453941207326255893565649331384110111506368496136308044876933451615791179710730009362176967763392454977819005683605494)]),
  (577230035879629131931190704163308784092398331664611118260026473387377909757917519736667781182382554803890157130110180624288535413628918,[(13,577230035879629131931190704163308784092398331664611118260026473387377909757917519736667781204683300002420780271645898896936896919609334),(16,577230035879629131931190704163308784092398331664611118260026473387377909757917519736667781539194477980380127394681672986662319509315574)]),
  (650827776483407631291090739109367410024066437603049174282477714873430417207242959859123912723754077947131801303654411512393784838954998,[(14,650827776483407631291090739109367410024066437603049174282477714873430417207242959859123912746054823145662424445190129785042146344935414),(17,650827776483407631291090739109367410024066437603049174282477714873430417207242959859123913080566001123621771568225903874767568934641654)]),
  (679216970444328982319102477998482362888859467251327362391963223340292904670799630597677076977367496237414355149998437811338919567794166,[(18,679217663611752512522817372602028398659785326360596206346107015960188058326126582004082836993269767470839502639336896434880238317314038),(19,679219743114023103133962056412666505972562903688402738208538393819873519292107436223300116974074345575523075682745117487559110047932406),(20,679219743114023103133962056412666505972562903688402738208538393819873519292107436223300117308585523553482422805780891577284532637638646)]),
  (565873007563613356178441886268711280838044586092637727112484192511298444738509415963837778442574771187289726556348527137891159159709686,[(21,565873007563613356178441886268711280838044586092637727112484192511298444738509415963837778464875516385820349697884245410539520665690102),(24,565873007563613356178441886268711280838044586092637727112484192511298444738509415963837778799386694363779696820920019500264943255396342)]),
  (565873180863401133820731278832929858515157716046657227847366841285495552831764547388671288491981784326794183011058237119412661139644406,[(22,565873180863401133820731278832929858515157716046657227847366841285495552831764547388671288514282529525324806152593955392061022645624822),(25,565873180863401133820731278832929858515157716046657227847366841285495552831764547388671288848793707503284153275629729481786445235331062)]),
  (662184458377010609309736982033932348963318714705273273624473796263002678143642114480736358075695387972116763534045913639335607477837814,[(23,662184458377010609309736982033932348963318714705273273624473796263002678143642114480736358097996133170647386675581631911983968983818230),(26,662184458377010609309736982033932348963318714705273273624473796263002678143642114480736358432507311148606733798617406001709391573524470)]),
  (662182434721200315483935753784703277916038347449688305570202305385638477558645302168756406087142847812210816549489614353733177619357686,[(27,662182434721200315483935753784703277916038347449688305570202305385638477558645302168756406109443593010741439691025332626381539125338102),(31,662182434721200315483935753784703277916038347449688305570202305385638477558645302168756406443954770988700786814061106716106961715044342)]),
  (608226239150645287681114542816966243297641007743062493411801863664122574709281378258757397318191919572537162513874799287053036417818614,[(28,608226239150645287681114542816966243297641007743062493411801863664122574709281378258757397340492664771067785655410517559701397923799030),(32,608226239150645287681114542816966243297641007743062493411801863664122574709281378258757397675003842749027132778446291649426820513505270)]),
  (662181687907117213126561202734441932724121949623534308026009638677586657284975776338352914705505918712669680473377284413634663323377654,[(29,662182381074540743330276097337987968495047808732803151980153431297481810940302727744758674721408189946094827962715743037175982072897526),(30,662184460576811333941420781148626075807825386060609683842584809157167271906283581963975954702212768050778401006123964089854853803515894),(33,662184460576811333941420781148626075807825386060609683842584809157167271906283581963975955036723946028737748129159738179580276393222134)]),
  (702720245168972110325016007496025364640389101515491852217874118182083642255512287071539922681199648868139537440802159373044220150276022,[(34,702720245168972110325016007496025364640389101515491852217874118182083642255512287071539934099181190515818585907089914969005311212249014),(38,702720245168972110325016007496025364640389101515491852217874118182083642255512287071540105368904315231004312901406248908421677141843894)]),
  (645143198349580970397162838935694676394279022925059895410122141343113638268535214198284019830578617781863782283005919660530093186211766,[(35,645143198349580970397162838935694676394279022925059895410122141343113638268535214198284031248560159429542830749293675256491184248184758),(39,645143198349580970397162838935694676394279022925059895410122141343113638268535214198284202518283284144728557743610009195907550177779638)]),
  (647989861981777532526326074364732354930345441694816600942211012985498371320484276313945302381654696350548035924651417940346826197426102,[(36,653668289515336961358742666613857390354983264825186273288160155166597115758870197589931181383337515854170541590988128051413656334622646),(37,670703572116015247855992443361232496628896734216295290326007581709893349074027961417888784134441349422000913191134991596730873560293302),(40,670703572116015247855992443361232496628896734216295290326007581709893349074027961417888955404164474137186640185451325536147239489888182)]),
  (694208365830911470362858041464481432229951217839122245563006819906764833000137099148953226024370340242947099143370223866733898410882974,[(41,694208365832233582300438538662385262846016759918779054928935382345334130590685910731425860134002260311505578179353161886745036189464478),(42,699886793364470899195274633713606467654589040969491917908955962087863577438523020424939105026053159746569604809706933977800728548079518),(47,694208365832233582300438538662385262846016759918779054928935382345334130590685910731426031403725385026691305173669495826161402119059358)]),
  (704999594250977528610185106417490409657778481922395098315258621467534123689182535392660612159062525919361914429388725226040364622542750,[(43,704999594250977528610185106417490409657778481922395098315258621467534123689182535392660623577044067567040962895676480822001455684515742),(48,704999594250977528610185106417490409657778481922395098315258621467534123689182535392660794846767192282226689889992814761417821614110622)]),
  (705526059468244353298764504395001044456257722772632700558124911269480446524888924458869967689139218310945938039043315280324763933603742,[(44,705526059468244353298764504395001044456257722772632700558124911269480446524888924458869979107120759958624986505331070876285854995576734),(49,705526059468244353298764504395001044456257722772632700558124911269480446524888924458870150376843884673810713499647404815702220925171614)]),
  (645098835639435490950148312811496393734449494263611641308884539260456926741891949580563897013578077643691158579561877091818597012862878,[(45,645098835639435490950148312811496393734449494263611641308884539260456926741891949580563908431559619291370207045849632687779688074835870),(50,645098835639435490950148312811496393734449494263611641308884539260456926741891949580564079701282744006555934040165966627196054004430750)]),
  (600198918468118891968959600021369862575287881240748240089456518453224321376479252213039679278325600954949950560525703497048403959740318,[(46,600198918468118891968959600021369862575287881240748240089456518453224321376479252213039690696307142602628999026813459093009495021713310),(51,600198918468118891968959600021369862575287881240748240089456518453224321376479252213039861966030267317814726021129793032425860951308190)]),
  (129565412365819083093411925531322339594408786692015749734229231666061475205891034783541221940004889752230701350120464169616610479041406,[(52,129570957705207324723131082359690625761815659566166501367379572625222704448506646034787347560743264622103089997693409360604632675249022),(53,492984774513622528368073829475324606771229467035674779874974331256381119262589996446636792968812839123328156018404575520228275541240702),(64,129570957705207324723131082359690625761815659566166501367379572625222704448506646034788032639635763482845997974958745118270096393628542)]),
  (128855608924124154489398330021857876649932714125977570675118721210229843909473340842223014846065444236023995218938527660798136171621246,[(54,128861154263512396119117486850226162817339587000128322308269062169391073152088952093469140466803819105896383866511472851786158367828862),(55,492274971071927599764060233965860143826753394469636600815863820800549487966172302505318585874873393607121449887222639011409801233820542),(65,128861154263512396119117486850226162817339587000128322308269062169391073152088952093469825545696317966639291843776808609451622086208382)]),
  (651353645668822186032455965223635995399322983342295557084693490508343492593605519168320049600474326843063427602328546699272763735796606,[(56,651353645668822186032455965223635995399322983342295557084693490508343492593605519168320095272400493433779621467479569083117127983688574),(66,651353645668822186032455965223635995399322983342295557084693490508343492593605519168320780351292992294522529444744904840782591702068094)]),
  (175530730586331025830894492494315503477725322074135841216188164532225010694385266937472445801345662160243600617201387428027480831421310,[(57,175530730586331025830894492494315503477725322074135841216188164532225010694385266937472491473271828750959794482352409811871845079313278),(67,175530730586331025830894492494315503477725322074135841216188164532225010694385266937473176552164327611702702459617745569537308797692798)]),
  (175525185204273689727518699754104139930908855389756109416080794590012873105142107519442285726109870579773358698271444757332251557751678,[(58,175530730543661931357237856582472426098315728263906861049231135549174102347757718770688411346848245449645747345844389948320273753959294),(59,538944547352077135002180603698106407107729535733415139556825894180332517161841069182537856754917819950870813366555556107943916619950974),(68,175530730543661931357237856582472426098315728263906861049231135549174102347757718770689096425740744310388655323109725705985737472338814)]),
  (705516829561223454912483187079326231282799026746675073229481013236807434871671640253794499908621034617543264432644538579486834782104446,[(60,705516829561223454912483187079326231282799026746675073229481013236807434871671640253794545580547201208259458297795560963331199029996414),(69,705516829561223454912483187079326231282799026746675073229481013236807434871671640253795230659439700069002366275060896720996662748375934)]),
  (705516829561223454282051088083798475309698961879512617864982162845422972374245394026748128132916182237670934727398647954100669212519294,[(61,705516829561223454282051088083798475309698961879512617864982162845422972374245394026748173804842348828387128592549670337945033460411262),(70,705516829561223454282051088083798475309698961879512617864982162845422972374245394026748858883734847689130036569815006095610497178790782)]),
  (711082742618901953265617289398943670853722240303126059082457992386384059411546985350233536569688146642895723675935692946997133711240062,[(62,711082742618901953265617289398943670853722240303126059082457992386384059411546985350233582241614313233611917541086715330841497959132030),(71,711082742618901953265617289398943670853722240303126059082457992386384059411546985350234267320506812094354825518352051088506961677511550)]),
  (708344046420820190262667184285443076346541903708914451918517754937344036617361286333592483509892269805135427808172594437872518805842814,[(63,708344046420820190262667184285443076346541903708914451918517754937344036617361286333592529181818436395851621673323616821716883053734782),(72,708344046420820190262667184285443076346541903708914451918517754937344036617361286333593214260710935256594529650588952579382346772114302)]),
  (651346438093891756770054539989903754237808559283289617797220217087539351145863101920566167238083400177594494588141676201613313810623421,[(73,651346438093891756770054539989903754237808559283289617797220217087539351145863101920566212910009566768310688453292698585457678058515389),(81,651346438093891756770054539989903754237808559283289617797220217087539351145863101920566897988902065629053596430558034343123141776894909)]),
  (175007435413791660834254539807224165960250716829100083851265449604980497304445731691127909173748757778975245460713998645198931715943357,[(74,175007435413791660834254539807224165960250716829100083851265449604980497304445731691127954845674924369691439325865021029043295963835325),(82,175007435413791660834254539807224165960250716829100083851265449604980497304445731691128639924567423230434347303130356786708759682214845)]),
  (174294835525541528489371048183734688981356365275810829654351673286387384355437846894305653890887559813436311732347664984367278770088893,[(75,174294835610156692494522868849579848409551058373846629073779669354822430150561788172553551828437945340436062057990362507414632880925629),(76,537714197673344973764032952127736956158177045619469859795096772876707028412136808557401224919695509184533766400631776334978943832288189),(83,174294835610156692494522868849579848409551058373846629073779669354822430150561788172554236907330444201178970035255698265080096599305149)]),
  (705513311297145846549266303589975242500903560683702572046667596583673412049943850596589247012765214506041032754112731266546578428259261,[(77,705513311297145846549266303589975242500903560683702572046667596583673412049943850596589292684691381096757226619263753650390942676151229),(84,705513311297145846549266303589975242500903560683702572046667596583673412049943850596589977763583879957500134596529089408056406394530749)]),
  (705513311307849271661013557353372858936861418252241958983101822416679710330090920223116823458791300897219972000885779568519274582240189,[(78,705513311307849271661013557353372858936861418252241958983101822416679710330090920223116869130717467487936165866036801952363638830132157),(85,705513311307849271661013557353372858936861418252241958983101822416679710330090920223117554209609966348679073843302137710029102548511677)]),
  (711080832042940442786990728644522842505962069500078658419774998717767831065699545567591459792608096957151118901754190908343754306612157,[(79,711080832042940442786990728644522842505962069500078658419774998717767831065699545567591505464534263547867312766905213292188118554504125),(86,711080832042940442786990728644522842505962069500078658419774998717767831065699545567592190543426762408610220744170549049853582272883645)]),
  (708341434395852502817630226961395328481258269882550328671860602290522599205789608596112323954434611139016913793212726950980814068509629,[(80,708341434395852502817630226961395328481258269882550328671860602290522599205789608596112369626360777729733107658363749334825178316401597),(87,708341434395852502817630226961395328481258269882550328671860602290522599205789608596113054705253276590476015635629085092490642034781117)]),
  (651346351443997802699341542352468786316536015433024701840921229062153867727131910024411974581669905815483670649113483673192392536349566,[(88,651346351443997802699341542352468786316536015433024701840921229062153867727131910024412020253596072406199864514264506057036756784241534),(96,651346351443997802699341542352468786316536015433024701840921229062153867727131910024412705332488571266942772491529841814702220502621054)]),
  (175007045511744769117785844021333039077077790381473412903691696478691104023891127101540650052272054162469486114916614045403704757836670,[(89,175007045511744769117785844021333039077077790381473412903691696478691104023891127101540695724198220753185679980067636429248069005728638),(97,175007045511744769117785844021333039077077790381473412903691696478691104023891127101541380803090719613928587957332972186913532724108158)]),
  (174294445623494636772902652937902201437154320310154279092250656273299816740121039391069901129981933082194834676836212944954636150496126,[(90,174294445708109800778054473603747360865349013408190078511678652341734862535244980669317799067532318609194585002478910468001990261332862),(91,537713807771298082047564556881904468613975000653813309232995755863619460796820001054165472158789882453292289345120324295566301212695422),(98,174294445708109800778054473603747360865349013408190078511678652341734862535244980669318484146424817469937492979744246225667453979712382)]),
  (705513224671782319878786043035814830736268664379601213524139234335410107464624479621245847615347303463217532182391167441637799780670334,[(92,705513224671782319878786043035814830736268664379601213524139234335410107464624479621245893287273470053933726047542189825482164028562302),(99,705513224671782319878786043035814830736268664379601213524139234335410107464624479621246578366165968914676634024807525583147627746941822)]),
  (705513224671783275732054588618502908173748097827254837698239035414237220164505382390487831398013524908635515695304633574051032626617214,[(93,705513224671783275732054588618502908173748097827254837698239035414237220164505382390487877069939691499351709560455655957895396874509182),(100,705513224671783275732054588618502908173748097827254837698239035414237220164505382390488562148832190360094617537720991715560860592888702)]),
  (705513224647251892478245477797478931638722344288218653518285313197488199851600999401178684386532168788243942932706688900490732461874046,[(94,705513224647251892478245477797478931638722344288218653518285313197488199851600999401178730058458335378960136797857711284335096709766014),(101,705513224647251892478245477797478931638722344288218653518285313197488199851600999401179415137350834239703044775123047042000560428145534)]),
  (705513224657955317589992731560876548074680205929835346650872138296015884854443056539912604694865388840080503477329134595059419624233854,[(95,705513224657955317589992731560876548074680205929835346650872138296015884854443056539912650366791555430796697342480156978903783872125822),(102,705513224657955317589992731560876548074680205929835346650872138296015884854443056539913335445684054291539605319745492736569247590505342)]),
  (129565109109697550954157295495442090732349404364010302820560729716693189313720012015241564570930825919156774771095428022828092399279037,[(103,129570654449085792583876452323810376899756277238161054453711070675854418556335623266487690191669200789029163418668373213816114595486653),(104,492984471257500996228819199439444357909170084707669332961305829307012833370418973678337135599738775290254229439379539373439757461478333),(111,129570654449085792583876452323810376899756277238161054453711070675854418556335623266488375270561699649772071395933708971481578313866173)]),
  (128855305668002622350143699985977627787873331797972123761450219260861558017302318073923357476991380402950068639913491514009618091858877,[(105,128860851007390863979862856814345913955280204672122875394600560220022787259917929325169483097729755272822457287486436704997640288066493),(106,492274667815806067624805603929979894964694012141631153902195318851181202074001279737018928505799329774047523308197602864621283154058173),(112,128860851007390863979862856814345913955280204672122875394600560220022787259917929325170168176622254133565365264751772462663104006446013)]),
  (651353813717261784554264389003249118955358860294709898930970005295095034132951706123759779377448494340107700601901644352453982125022141,[(107,651353813717261784554264389003249118955358860294709898930970005295095034132951706123759825049374660930823894467052666736298346372914109),(113,651353813717261784554264389003249118955358860294709898930970005295095034132951706123760510128267159791566802444318002493963810091293629)]),
  (175530427331531282847985598792765378241834997992263048390366986128648216118050370035873527397646181497711807088970261034986149058960317,[(108,175530427331531282847985598792765378241834997992263048390366986128648216118050370035873573069572348088428000954121283418830513306852285),(114,175530427331531282847985598792765378241834997992263048390366986128648216118050370035874258148464846949170908931386619176495977025231805)]),
  (175524881949473946744609806052554014695018515015574091805649219124350531638027260569017991873181855274611079978642728793906955751775165,[(109,175530427288862188374328962880922300862425387889724843438799560083511760880642871820264117493920230144483468626215673984894977947982781),(110,538944244097277392019271709996556281871839195359233121946394318714670175694726222232113562901989804645708534646926840144518620813974461),(115,175530427288862188374328962880922300862425387889724843438799560083511760880642871820264802572812729005226376603481009742560441666362301)]),
  (249009894206543143259628175255048244831642580893130810831351636285468089409317369497354005996940404799143383159507999341070454546611675,[(116,249015439545931384889347332083416530999049453767281562464501977244630161150266329206093669289974082441758129102693126541104146982747611),(117,612429256354346588534290079199050512008463261236789840972096735875788575964349679617943114698043656942983195123404292700727789848739291),(128,249015439545931384889347332083416530999049453767281562464501977244642798625266556068497419453296122893636396514141192434454664300051931)]),
  (249009883375802150600195130614003483716178085392078867828150170559530079473893029802732707291684784215831958882222707854726883547397595,[(118,249015428715190392229914287442371769883584958266229619461300511518692151214841989511472370584718461858446704825407835054760575983533531),(119,612429245523605595874857034558005750892998765735737897968895270149850566028925339923321815992788036359671770846119001214384218849525211),(129,249015428715190392229914287442371769883584958266229619461300511518704788689842216373876120748040502310324972236855900948111093300837851)]),
  (249010600901692242785013804016387467891030633142699780148658239109098128002259921032030122141065501829232290651767709933396034907389403,[(120,249016146241080484414732960844755754058437506016850531781808580068260199743208880740769785434099179471847036594952837133429727343525339),(121,612429963049495688059675707960389735067851313486358810289403338699418614557292231152619230842168753973072102615664003293053370209517019),(130,249016146241080484414732960844755754058437506016850531781808580068272837218209107603173535597421219923725304006400903026780244660829659)]),
  (249010600901527618523750518716118867082490944172818734455193106311768862338583723512254953248138394981413033362674986665544583493828059,[(122,249016146240915860153469675544487153249897817046969486088343447270930934079532683220994616541172072624027779305860113865578275929963995),(123,612429963049331063798412422660121134259311624516477764595938205902089348893616033632844061949241647125252845326571280025201918795955675),(131,249016146240915860153469675544487153249897817046969486088343447270943571554532910083398366704494113075906046717308179758928793247268315)]),
  (653658153245926873068232608519835869725615969624459315848060149612534641904944802431463562624873995229476495942538546990497663473794523,[(124,653658153245926873068232608519835869725615969624459315848060149612535484403278150888957145969095464592935047103301751383387697961614811),(132,653658153245926873068232608519835869725615969624459315848060149612548121878278377751360896132417505044813314514749817276738215278919131)]),
  (653658153415157201078536249842352194118045102366663252457485172514502423310185807637424738406518182306248570087364164800603539287948763,[(125,653658153415157201078536249842352194118045102366663252457485172514503265808519156094918321750739651669707121248127369193493573775769051),(133,653658153415157201078536249842352194118045102366663252457485172514515903283519382957322071914061692121585388659575435086844091093073371)]),
  (653659537190353253187652343917194294861625344609141235232758500791144870865790064311138753557942358354508811223185719754270406319390171,[(126,653659537190353253187652343917194294861625344609141235232758500791145713364123412768632336902163827717967362383948924147160440807210459),(134,653659537190353253187652343917194294861625344609141235232758500791158350839123639631036087065485868169845629795396990040510958124514779)]),
  (653659537190350679093988940609597333741496095744388677647280759796698252822576029851649493337108951253062246598568028975567150763589083,[(127,653659537190350679093988940609597333741496095744388677647280759796699095320909378309143076681330420616520797759331233368457185251409371),(135,653659537190350679093988940609597333741496095744388677647280759796711732795909605171546826844652461068399065170779299261807702568713691)]),
  (249012192319044267797042068849836049615404561683562876208140753301855152357833799420874049611766530046686433939677869753997267134430683,[(136,249012192403659431802193889515681209043599254781598675627568749370291040651291089156615485221612218346428541560932749286090291485195739),(137,612431554466847713071703972793838316792225242027221906348885852892175638912866109541463158312869782190526245903574163113654602436558299),(144,249012192403659431802193889515681209043599254781598675627568749370303678126291316019019235384934258798306808972380815179440808802500059)]),
  (249012181488469190208595603638689700062075180145274503882078684352748135204346447669155561701813026459422789659188770851385502181735899,[(138,249012181573084354213747424304534859490269873243310303301506680421184023497803737404896997311658714759164897280443650383478526532500955),(139,612431543636272635483257507582691967238895860488933534022823783943068621759378757789744670402916278603262601623085064211042837483863515),(145,249012181573084354213747424304534859490269873243310303301506680421196660972803964267300747474980755211043164691891716276829043849805275)]),
  (653654906273457037966828539802518724179914875516579189408892749231727528528412312667377995912846969639711048718836907953970160718429659,[(140,653654906273457037966828539802518724179914875516579189408892749231728371026745661124871579257068439003169599879600112346860195206249947),(146,653654906273457037966828539802518724179914875516579189408892749231741008501745887987275329420390479455047867291048178240210712523554267)]),
  (653654906104229303908799429100542270885506216283389929626006667962599614044373921538234573304797738469689468706088009432982261457599963,[(141,653654906104229303908799429100542270885506216283389929626006667962600456542707269995728156649019207833148019866851213825872295945420251),(147,653654906104229303908799429100542270885506216283389929626006667962613094017707496858131906812341248285026287278299279719222813262724571)]),
  (611067390355115304217161874369912076157104281511567112169770959588743555009619421369980122817044213617367980387917768354669614109408731,[(142,611067390355115304217161874369912076157104281511567112169770959588744397507952769827473706161265682980826531548680972747559648597229019),(148,611067390355115304217161874369912076157104281511567112169770959588757034982952996689877456324587723432704798960129038640910165914533339)]),
  (657858295101863537628312477558857307372141223182083545119586394261184298827967944563811414111804240422558839363256928100070044485926363,[(143,657858295101863537628312477558857307372141223182083545119586394261185141326301293021304997456025709786017390524020132492960078973746651),(149,657858295101863537628312477558857307372141223182083545119586394261197778801301519883708747619347750237895657935468198386310596291050971)]),
  (249012195026688044286524457664852595774610237683795486254259156294542066947385145007355456279781954927704748421697168158212030069587419,[(150,249012195111303208291676278330697755202804930781831285673687152362977955240842434743096891889627643227446856042952047690305054420352475),(151,612431557174491489561186361608854862951430918027454516395004255884862553502417455127944564980885207071544560385593461517869365371715035),(158,249012195111303208291676278330697755202804930781831285673687152362990592715842661605500642052949683679325123454400113583655571737656795)]),
  (249012184196112955350300207892096233084917307304146338065232177451386409424789292832869098178631795253132422734352364703291403908529627,[(152,249012184280728119355452028557941392513112000402182137484660173519822297718246582568610533788477483552874530355607244235384428259294683),(153,612431546343916400624962111836098500261737987647805368205977277041706895979821602953458206879735047396972234698248658062948739210657243),(159,249012184280728119355452028557941392513112000402182137484660173519834935193246809431014283951799524004752797767055310128734945576599003)]),
  (653654903565813266441998931733193172524298213575430814377136802293587943618340166454555778078747319683616208356097710746306206528028123,[(154,653654903565813266441998931733193172524298213575430814377136802293588786116673514912049361422968789047074759516860915139196241015848411),(160,653654903565813266441998931733193172524298213575430814377136802293601423591673741774453111586290829498953026928308981032546758333152731)]),
  (653654903396585528837789263355713590124775945329316312137074186682569829018955368943297396035949133486310665403706404552721788139584987,[(155,653654903396585528837789263355713590124775945329316312137074186682570671517288717400790979380170602849769216564469608945611822627405275),(161,653654903396585528837789263355713590124775945329316312137074186682583308992288944263194729543492643301647483975917674838962339944709595)]),
  (611067393062841709471778536008666404899568188928952231702831127070639507796375293408120032750025534458707056116151502148362371331898843,[(156,611067393062841709471778536008666404899568188928952231702831127070640350294708641865613616094247003822165607276914706541252405819719131),(162,611067393062841709471778536008666404899568188928952231702831127070652987769708868728017366257569044274043874688362772434602923137023451)]),
  (657858292394137137338348596665793973133266329823782660600888682833835675720691271899333616016013356311979011298668613954266659521674715,[(157,657858292394137137338348596665793973133266329823782660600888682833836518219024620356827199360234825675437562459431818347156694009495003),(163,657858292394137137338348596665793973133266329823782660600888682833849155694024847219230949523556866127315829870879884240507211326799323)]),
  (249009896914270187220765280595094516040711088389545419788875528497289445767563124664081960513945242976622552344503008089257029687688667,[(164,249015442253658428850484437423462802208117961263696171422025869456451517508512084372821623806978920619237298287688135289290722123824603),(165,612429259062073632495427184539096783217531768733204449929620628087609932322595434784671069215048495120462364308399301448914364989816283),(176,249015442253658428850484437423462802208117961263696171422025869456464154983512311235225373970300961071115565699136201182641239441128923)]),
  (249009886083529194561332235954049754925246592888493476785674062771351435832138784969460661808689622393311128067217716602913458688474587,[(166,249015431422917436191051392782418041092653465762644228418824403730513507573087744678200325101723300035925874010402843802947151124610523),(167,612429248231332639835994139898052022102067273232152506926419162361671922387171095090049770509792874537150940031114009962570793990602203),(177,249015431422917436191051392782418041092653465762644228418824403730526145048087971540604075265045340487804141421850909696297668441914843)]),
  (249010598193965834299432634126488546074750822203477515091484608939901681830502590341683700403837689939504669271373499595766282636344795,[(168,249016143533354075929151790954856832242157695077628266724634949899063753571451550050423363696871367582119415214558626795799975072480731),(169,612429960341769279574094538070490813251571502547136545232229708530222168385534900462272809104940942083344481235269792955423617938472411),(178,249016143533354075929151790954856832242157695077628266724634949899076391046451776912827113860193408033997682626006692689150492389785051)]),
  (249010598193801221385947133387829958402574682074957245260984386036621056535934893244676401702107239178994093389136480880223692431146459,[(170,249016143533189463015666290216198244569981554949107996894134726995783128276883852953416064995140916821608839332321608080257384867282395),(171,612429960341604666660609037331832225579395362418616275401729485626941543090967203365265510403210491322833905353032774239881027733274075),(179,249016143533189463015666290216198244569981554949107996894134726995795765751884079815819815158462957273487106743769673973607902184586715)]),
  (653658150538200788703554410170922948116720022466604211376821758292102486275849015066424433223700672833503087245460397928189759466618331,[(172,653658150538200788703554410170922948116720022466604211376821758292103328774182363523918016567922142196961638406223602321079793954438619),(180,653658150538200788703554410170922948116720022466604211376821758292115966249182590386321766731244182648839905817671668214430311271742939)]),
  (653658150707431116713858051493439272509149155208808147986246781194070267681090020272385609005344859910275161390286015738295635280772571,[(173,653658150707431116713858051493439272509149155208808147986246781194071110179423368729879192349566329273733712551049220131185669768592859),(181,653658150707431116713858051493439272509149155208808147986246781194083747654423595592282942512888369725611979962497286024536187085897179)]),
  (653659539898079656708580733061375449687176064371257056424200290857596086392474826867905034159285918604504273508761902831525627013479899,[(174,653659539898079656708580733061375449687176064371257056424200290857596928890808175325398617503507387967962824669525107224415661501300187),(182,653659539898079656708580733061375449687176064371257056424200290857609566365808402187802367666829428419841092080973173117766178818604507)]),
  (653659539898077086161097887429281617672160424519429741295899084205039668464607198790530733373201466530341671823786619725418890585292251,[(175,653659539898077086161097887429281617672160424519429741295899084205040510962940547248024316717422935893800222984549824118308925073112539),(183,653659539898077086161097887429281617672160424519429741295899084205053148437940774110428066880744976345678490395997890011659442390416859)])]
def row6:List Group:=[
  (578380798053197456901583506861442547894248748544572623945818853779372008609867748052606191490604910287357074797406917822096035941433302,[(0,578380798053197456901583506861442552268750198110596472690823308014614739316206609839031064342146123107263073196158764269122389987540950),(4,578380798053197456901583506861442617886271941600954203865890121543255699911289536635404157115264315405853049177436460974517700679155670)]),
  (578380798053197457532015605856970303867348813395820735745204531621784239166595727396437966440794635709135191067371818657781881845563350,[(1,578380798053197457532015605856970308241850262961844584490208985857026969872934589182862839292335848529041189466123665104808235891670998),(5,578380798053197457532015605856970373859372006452202315665275799385667930468017515979235932065454040827631165447401361810203546583285718)]),
  (566347410903781479369555785766283625999449343291563976989117035364193102192846238990381981896637503547998732175627454823483796443086806,[(2,566347410903781479369555785766283630373950792857587825734121489599435832899185100776806854748178716367904730574379301270510150489194454),(6,566347410903781479369555785766283695991472536347945556909188303128076793494268027573179947521296908666494706555656997975905461180809174)]),
  (566347410903781479999987884761811381972549408142812088788502713206605332749574218334213756846827228969776848445592355659169642347216854,[(3,566347410903781479999987884761811386347050857708835937533507167441848063455913080120638629698368441789682846844344202106195996393324502),(7,566347410903781479999987884761811451964572601199193668708573980970489024050996006917011722471486634088272822825621898811591307084939222)]),
  (608270989469845753009694301873440147262422761558542422622660206180697933978658614884829016894458814728267125442636338524044904045213598,[(8,608270989469845753009694301873440151636924211124566271367664660415940664684997476671253889746000027548173123841388184971071258091321246),(10,608270989469845753009694301873440217254445954614924002542731473944581625280080403467626982519118219846763099822665881676466568782935966)]),
  (662226318944699559309585176405154376483646742408707792625893035974842588104292379024554174097204167009643301975350425975268915934132126,[(9,662226318944699559309585176405154380858148191974731641370897490210085318810631240810979046948745379829549300374102272422295269980239774),(11,662226318944699559309585176405154446475669935465089372545964303738726279405714167607352139721863572128139276355379969127690580671854494)]),
  (578379528836925681607520928914831424208087946587850646831153761767507505000704338996020655310365717994788338210373073028185748332855254,[(12,578380227419719708140952346132467663383474163971410653628689302767245589543963532210288960303928144987571946060473850275507873387626454),(13,578381608339196272218665612725469531520865523915657178693585139627192965966685193215237935291181185135213381284612122068302436646240214),(14,578382306921990298752097029943105770696251741299217185491120680626931050509944386429506240284732723092255519103882071328186745118244822),(15,578383687841466862829810296536107638833643101243463710556016517486878426932666047434455215271985763239896954328020343120981308376858582),(20,578380227419719708140952346132467663383474163971410653628689302767245589543963532210288961017541102304810416558786007012817624996233174),(21,578382306921990298752097029943105770696251741299217185491120680626931050509944386429506240998345680409493989602194228065496496726851542)]),
  (566345806106108162890723737974996386031216133124199676772804959396605138011028300387835576396537775033033119760747955370188072925773782,[(16,566346504688902189424155155192632625206602350507759683570340500396343222554287493602103881390100202025816727610848732617510197980544982),(17,566347885608378753501868421785634493343993710452006208635236337256290598977009154607052856377353242173458162834987004410304761239158742),(18,566348584191172780035299839003270732519379927835566215432771878256028683520268347821321161370904780130500300654256953670189069711163350),(19,566349965110649344113013105596272600656771287779812740497667715115976059942990008826270136358157820278141735878395225462983632969777110),(22,566346504688902189424155155192632625206602350507759683570340500396343222554287493602103882103713159343055198109160889354819949589151702),(23,566348584191172780035299839003270732519379927835566215432771878256028683520268347821321162084517737447738771152569110407498821319770070)]),
  (566346024568934418962856487134201761001616542583193380032931827067832334178451647375135990317643292583156132909678969823107581101457366,[(24,566347410903781479370286276341293832543468260801731067941219412307622641489105550187947510304857233688686651636115278512331312171302870),(25,566351569908322660592575643962570047169023415457344131666082168026993563421067258626382070266466389898053797722931720617689055632539606),(36,566351569908322660592575643962570047169023415457344131666082168026993563421067258626382070980079347215292268221243877354998807241146326)]),
  (566346024568934419593288586129729516974716607434441491832317504910244564735179626718967765267833018004934249179643870658793427005587414,[(26,566347410903781480000718375336821588516568325652979179740605090150034872045833529531779285255046959110464767906080179348017158075432918),(27,566351569908322661223007742958097803142123480308592243465467845869405793977795237970213845216656115319831913992896621453374901536669654),(37,566351569908322661223007742958097803142123480308592243465467845869405793977795237970213845930269072637070384491208778190684653145276374)]),
  (578379411718350396493423227079644603857136524808014249305900342295451718710018354353840529548204357525046290469562779280594457080086486,[(28,578380798053197456900853016286736675398988243026551937214187927535242026020672257166652049535418298630576809195999087969818188149931990),(29,578384957057738638123142383908012890024543397682165000939050683254612947952633965605086609497027454839943955282815530075175931611168726),(38,578384957057738638123142383908012890024543397682165000939050683254612947952633965605086610210640412157182425781127686812485683219775446)]),
  (578379411718350397123855326075172359830236589659262361105286020137863949266746333697672304498394082946824406739527680116280302984216534,[(30,578380798053197457531285115282264431372088307877800049013573605377654256577400236510483824485608024052354925465963988805504034054062038),(31,578384957057738638753574482903540645997643462533413112738436361097025178509361944948918384447217180261722071552780430910861777515298774),(39,578384957057738638753574482903540645997643462533413112738436361097025178509361944948918385160830137578960542051092587648171529123905494)]),
  (634234041864037556704100425314213491568232499417916619220832449915942394280198926419058632483784204742061808516768325564646955193188310,[(32,634234041864037556704100425314213491568232499417916619220832449915942394280198926419058632483795093777803278547599153552084771775954902),(40,634234041864037556704100425314213491568232499417916619220832449915942394280198926419058633197408051095041749045911310289394523384561622)]),
  (634234085187001527341832603878392536030073794023406259123620055792310632440773651410929525153322326925567336740870184384015555169861590,[(33,634234085187001527341832603878392536030073794023406259123620055792310632440773651410929525153333215961308806771701012371453371752628182),(41,634234085187001527341832603878392536030073794023406259123620055792310632440773651410929525866946173278547277270013169108763123361234902)]),
  (680182766850295565206244532861518878237991741547048454603393446959195699839973388151324674726545388996031648265557636619155705822166998,[(34,680182766850295565206244532861518878237991741547048454603393446959195699839973388151324674726556278031773118296388464606593522404933590),(42,680182766850295565206244532861518878237991741547048454603393446959195699839973388151324675440169235349011588794700621343903274013540310)]),
  (680182766850956621174880867373766127611601547459170924774026255062078983805405549637182321773349298662575082939221170427685264701767638,[(35,680182766850956621174880867373766127611601547459170924774026255062078983805405549637182321773360187698316552970051998415123081284534230),(43,680182766850956621174880867373766127611601547459170924774026255062078983805405549637182322486973145015555023468364155152432832893140950)]),
  (566346131361835514428060340109464835076037139704994281052705708707112611441082472338807395767100712034487110389381160212457950581604310,[(44,566346829944629540961491757327101074251423357088554287850241249706850695984341665553075700760663139027270718239481937459780075636375510),(45,566348210864106105039205023920102942388814717032800812915137086566798072407063326558024675747916179174912153463620209252574638894989270),(46,566348909446900131572636441137739181564200934416360819712672627566536156950322519772292980741467717131954291282890158512458947366993878),(47,566350290366376695650349707730741049701592294360607344777568464426483533373044180777241955728720757279595726507028430305253510625607638),(52,566346829944629540961491757327101074251423357088554287850241249706850695984341665553075701474276096344509188737794094197089827244982230),(53,566348909446900131572636441137739181564200934416360819712672627566536156950322519772292981455080674449192761781202315249768698975600598)]),
  (578379365193695531277167773567560956335791425600312635359392128807704428607682629551560654948015379004118466653751785237279194348502998,[(48,578380063776489557810599190785197195511177642983872642156927669807442513150941822765828959941577805996902074503852562484601319403274198),(49,578381444695966121888312457378199063648569002928119167221823506667389889573663483770777934928830846144543509727990834277395882661887958),(50,578382143278760148421743874595835302823955220311679174019359047667127974116922676985046239922382384101585647547260783537280191133892566),(51,578383524198236712499457141188837170961346580255925699084254884527075350539644337989995214909635424249227082771399055330074754392506326),(54,578380063776489557810599190785197195511177642983872642156927669807442513150941822765828960655190763314140545002164719221911071011880918),(55,578382143278760148421743874595835302823955220311679174019359047667127974116922676985046240635995341418824118045572940274589942742499286)]),
  (578379411718350396494153717654350480726898479892245280996189392765632660856498389132312203692220806019360608875396615185361638571098070,[(56,578380798053197456901583506861442552268750198110782968904476978005422968167152291945123723679434747124891127601832923874585369640943574),(57,578384957057738638123872874482718766894305352766396032629339733724793890099114000383558283641043903334258273688649365979943113102180310),(68,578384957057738638123872874482718766894305352766396032629339733724793890099114000383558284354656860651496744186961522717252864710787030)]),
  (578379411718350397124585816649878236699998544743493392795575070608044891413226368476143978642410531441138725145361516021047484475228118,[(58,578380798053197457532015605856970308241850262962031080703862655847835198723880271288955498629624472546669243871797824710271215545073622),(59,578384957057738638754304973478246522867405417617644144428725411567206120655841979727390058591233628756036389958614266815628959006310358),(69,578384957057738638754304973478246522867405417617644144428725411567206120655841979727390059304846586073274860456926423552938710614917078)]),
  (566346024568934418962125996559191558832099074639236634039487574350453754439476880070087994098253399280002266253617152186749399072751574,[(60,566347410903781479369555785766283630373950792857774321947775159590244061750130782882899514085467340385532784980053460875973130142597078),(61,566351569908322660591845153387559844999505947513387385672637915309614983682092491321334074047076496594899931066869902981330873603833814),(70,566351569908322660591845153387559844999505947513387385672637915309614983682092491321334074760689453912138401565182059718640625212440534)]),
  (566346024568934419592558095554719314805199139490484745838873252192865984996204859413919769048443124701780382523582053022435244976881622,[(62,566347410903781479999987884761811386347050857709022433747160837432656292306858762226731289035657065807310901250018361711658976046727126),(63,566351569908322661222277252383087600972606012364635497472023593152027214238820470665165848997266222016678047336834803817016719507963862),(71,566351569908322661222277252383087600972606012364635497472023593152027214238820470665165849710879179333916517835146960554326471116570582)]),
  (664212189750615163134440749333407844047572927534683420324215791884049616524295188304585026854001416474340217089146382613507216225845206,[(64,664212189750615163134440749333407844047572927534683420324215791884049616524295188304585026854012305510081687119977210600945032808611798),(72,664212189750615163134440749333407844047572927534683420324215791884049616524295188304585027567625262827320157618289367338254784417218518)]),
  (610278175537613101846802222901146806124985398351159714621972532143005496053622231737934019358598198178141308768278694137439436637454294,[(65,610278175537613101846802222901146806124985398351159714621972532143005496053622231737934019358609087213882778799109522124877253220220886),(73,610278175537613101846802222901146806124985398351159714621972532143005496053622231737934020072222044531121249297421678862187004828827606)]),
  (664212188735902613250843319149318229033003401519951457637696010526565447506985844778415689160992557086713350117016830295740645162074070,[(66,664212188735902613250843319149318229033003401519951457637696010526565447506985844778415689161003446122454820147847658283178461744840662),(74,664212188735902613250843319149318229033003401519951457637696010526565447506985844778415689874616403439693290646159815020488213353447382)]),
  (610278217845203466631686187573057868211218078938211783676415294503733658163629475122633199741712633671257643390240777790685360458547158,[(67,610278217845203466631686187573057868211218078938211783676415294503733658163629475122633199741723522706999113421071605778123177041313750),(75,610278217845203466631686187573057868211218078938211783676415294503733658163629475122633200455336480024237583919383762515432928649920470)]),
  (430010513027074653289266253110884033594539143867500593842049469486957815912969281465954233197591348593300771451162899998947877760907230,[(76,430010513027074653289266253110884033594539143867500593842049469486957815912969281465954233197634904736266651574486211948699144091973598),(79,430010513027074653289266253110884033594539143867500593842049469486957815912969281465954236052086734005220533567734838897938150526400478)]),
  (430017423129730507840411743036112433859632800623558934370528963422385595597162127612410298517579468659043442250156552131172537271695326,[(77,430017423129730507840411743036112433859632800623558934370528963422385595597162127612410298517623024802009322373479864080923803602761694),(80,430017423129730507840411743036112433859632800623558934370528963422385595597162127612410301372074854070963204366728491030162810037188574)]),
  (600962016027002614379470412720545454029475479636076348829675810343830386395073176451691478219278806101403827313455298979860263403894750,[(78,600962016027002614379470412720545454029475479636076348829675810343830386395073176451691478219322362244369707436778610929611529734961118),(81,600962016027002614379470412720545454029475479636076348829675810343830386395073176451691481073774191513323589430027237878850536169387998)]),
  (180939804364624465126476375982954899753352687069913670572223501558314654575677436526067467557806669541129615942065858226040241200684982,[(82,180939804364624465126476375982954899753352687069913670572223501558314654575677436526067467568957042140394927512833717362364421953675190),(87,180939804364624465126476375982954899753352687069913670572223501558314654575677436526068198308625334992588717784482216367550069166956470)]),
  (77954428650425011412412425946823136490596204105330280950115474822702863522522791635342037051829393268167111253655300813929254418767798,[(83,168809269187375872731077901932823703284801374191245038485301749720282774536697532051115918402200211562527738025206432191945260375334838),(84,441373790798228456687074329890825403667416884448989311090860574413022507579221753298437562419861548647813683627556248917020735986065334),(88,168809269187375872731077901932823703284801374191245038485301749720282774536697532051116649141868504414721528296854931197130907588616118)]),
  (169519064510218482207103237132977635491758522213510909118675794114902629447192817738630616751966490836813025320660276600007321408364470,[(85,169519064510218482207103237132977635491758522213510909118675794114902629447192817738630616763116863436078336891428135736331502161354678),(89,169519064510218482207103237132977635491758522213510909118675794114902629447192817738631347502785156288272127163076634741517149374635958)]),
  (633794400095608483656345173878150068018262212043551435317008531855279916868458470178730977195593092524301077360130726347819775569026998,[(86,633794400095608483656345173878150068018262212043551435317008531855279916868458470178730977206743465123566388930898585484143956322017206),(90,633794400095608483656345173878150068018262212043551435317008531855279916868458470178731707946411757975760179202547084489329603535298486)]),
  (431496086994192075681112968234239747827316254434742013744443930058566170744957863560598966010686802203147876012084186411559737483966430,[(91,431496260286047958232041691885126257863673081603565186919230991772350641835374316858806624221972486916848006698722833111039565306378206),(92,431496433577903840782970415536012766806404546380882397907766939927324430249206054710408064220372868425571637785673518198762804617263070),(100,431496260286047958232041691885126274268053517476154619712997695154510881984145048557899897415252034991495500694042257287388392979281886),(101,431496433577903840782970415536012783210784982253471830701533643309484670397976786409501337413652416500219131780992942375111632290166750)]),
  (430014672031615834511555620732160247126468936131794191594314781638326284019291956563875234283647381758285352467288852047763278695086046,[(93,430014672031615834511555620732160248220094298523300153780565895197136966695876672010481452496532684963261852066976813659519867206612958),(102,430014672031615834511555620732160264624474734395889586574332598579297206844647403709574725689812233037909346062296237835868694879516638)]),
  (647276506538634184090535694430094212126981965152329517003330454562764184603627381762475860886412340065140156759808576414100875657459678,[(94,647276506538634184090535694430094213220607327543835479189581568121574867280212097209082079099297643270116656359496538025857464168986590),(103,647276506538634184090535694430094229624987763416424911983348271503735107428982828908175352292577191344764150354815962202206291841890270)]),
  (601849086237808165558206615677966048739727322131804245697795905153509092547245557595283719355175554344298575921342815127921143970641886,[(95,601849086237808165558206615677966049833352684523310207884047018712319775223830273041889937568060857549275075521030776739677732482168798),(104,601849086237808165558206615677966066237733120395899640677813722094480015372601004740983210761340405623922569516350200916026560155072478)]),
  (601849086237808353584580136984169747862613511048361703206139902057412643860175053959585385415770377330398356633282637901498394515191774,[(96,601849086237808353584580136984169748956238873439867665392391015616223326536759769406191603628655680535374856232970599513254983026718686),(105,601849086237808353584580136984169765360619309312457098186157718998383566685530501105284876821935228610022350228290023689603810699622366)]),
  (647276506537965411633008852414831066663524505822188090567782041246205261733140126181836719172367049348458511447651480416883281328191454,[(97,647276506537965411633008852414831067757149868213694052754033154805015944409724841628442937385252352553435011047339442028639869839718366),(106,647276506537965411633008852414831084161530304086283485547799858187176184558495573327536210578531900628082505042658866204988697512622046)]),
  (600960629692155553972040623513453381393998399026219194948790781536037625258780240298366399356522630987232213547159328221532006389757918,[(98,600962016027002614379470412720545454029475479636262845043329480334638615246018858557784137556610986261997761842452770535074509388363742),(99,600966175031543795601759780341821668655030634291875908768192236054009537177980566996218697518220142471364907929269212640432252849600478),(107,600966175031543795601759780341821685059411070164465341561958939436169777326751298695311970711499690546012401924588636816781080522504158)]),
  (647278586551236592183325043074837306057978704544686580525065179288589195204359464106661644621738703128186009678883237724755645857380318,[(108,647278586551236592183325043074837306604791385740439561618190736067994536542651821829964753728181354730674259478727218530633940113143774),(112,647278586551236592183325043074837314806981603676734278015074087759074656617037187679511390324821128767998006476386930618808353949595614)]),
  (647278586551237261820420194886975603735203855887441988572679016429142405535968402733585322182078565527568393162399714122088588043466718,[(109,647278586551237261820420194886975604282016537083194969665804573208547746874260760456888431288521217130056642962243694927966882299230174),(113,647278586551237261820420194886975612484206755019489686062687924899627866948646126306435067885160991167380389959903407016141296135682014)]),
  (645504088714787625642733703795955909506586072380923657252310289352503687097522694660903697781111927480196262094909934627085272659900382,[(110,645504088714787625642733703795955910053398753576676638345435846131909028435815052384206806887554579082684511894753915432963566915663838),(114,645504088714787625642733703795955918255588971512971354742319197822989148510200418233753443484194353120008258892413627521137980752115678)]),
  (645504088714800536773915113642736784350958126743035778285445646824684765008703111175152015726380942084065448160476746077838529032730590,[(111,645504088714800536773915113642736784897770807938788759378571203604090106346995468898455124832823593686553697960320726883716823288494046),(115,645504088714800536773915113642736793099961025875083475775454555295170226421380834748001761429463367723877444957980438971891237124945886)]),
  (430724475600119882563514412083256963309958178890185650846236990611292849797542247637966801380458089252186380495525337352517864658941918,[(116,430724475600119882563514412083256964403583541281691613032488104170103532474126963084573019593343392457162880095213298964274453170468830),(123,430724475600119882563514412083256980807963977154281045826254807552263772622897694783666292786622940531810374090532723140623280843372510)]),
  (646211801438889554945035078472175766423326860662186647078731183822567495313894096325469803283504700580960703581446700420898052040931294,[(117,646211801438889554945035078472175767516952223053692609264982297381378177990478811772076021496390003785937203181134662032654640552458206),(124,646211801438889554945035078472175783921332658926282042058749000763538418139249543471169294689669551860584697176454086209003468225361886)]),
  (600252028589168752382769016162076593458840992776092253632776670475047685661544860982505641044559129746391928458463191327887119609608158,[(118,600252028589168752382769016162076594552466355167598215819027784033858368338129576429111859257444432951368428058151152939643708121135070),(125,600252028589168752382769016162076610956846791040187648612794487416018608486900308128205132450723981026015922053470577115992535794038750)]),
  (600250815546176928963798344331190637021230639370008445235824663218130257532363775139164486378989777975671748344376867911346080725186526,[(119,600252201881023989371228133538282709656707719980052095330363362016731247519602393398582224579078133250437296639670310224888583723792350),(120,600256360885565170593517501159558924282262874635665159055226117736102169451564101837016784540687289459804442726486752330246327185029086),(126,600256360885565170593517501159558940686643310508254591848992821118262409600334833536110057733966837534451936721806176506595154857932766)]),
  (611653073039386791795212138312565586342036021887362300943817741207223360354128883957851152484642707740549318593388997747132830060492766,[(121,611653246331242674346140861963452096378392849056185474118604802921007831444545337256058810695928392454249449280027644446612657882904542),(122,611653419623098556897069585614338605321124313833502685107140751075981619858377075107660250694328773962973080366978329534335897193789406),(127,611653246331242674346140861963452112782773284928774906912371506303168071593316068955152083889207940528896943275347068622961485555808222),(128,611653419623098556897069585614338621725504749706092117900907454458141860007147806806753523887608322037620574362297753710684724866693086)]),
  (645149176184351022546978286258816921466416922189563847144239388949283359640564073849179231637664971568362487462096678761985825535014878,[(129,645149176184351022546978286258816922013229603385316828237364945728688700978856431572482340744107623170850737261940659567864119790778334),(133,645149176184351022546978286258816930215419821321611544634248297419768821053241797422028977340747397208174484259600371656038533627230174)]),
  (646213892282899171713223285041424925975930857334417005014292289624302966051650607872798483556573714559965142009884246689782894119729118,[(130,646213892282899171713223285041424926522743538530169986107417846403708307389942965596101592663016366162453391809728227495661188375492574),(134,646213892282899171713223285041424934724933756466464702504301198094788427464328331445648229259656140199777138807387939583835602211944414)]),
  (646213881452150409017567318067070051726951621934308869779243428025566548584172775698506309180453280128326355380767976380080919104305118,[(131,646213881452150409017567318067070052273764303130061850872368984804971889922465133421809418286895931730814605180611957185959213360068574),(135,646213881452150409017567318067070060475954521066356567269252336496052009996850499271356054883535705768138352178271669274133627196520414)]),
  (646213881452151084840777441272824454890221127194514896212044427620759547118019820285033233909866684926300349177828491005234318392801246,[(132,646213881452151084840777441272824455437033808390267877305169984400164888456312178008336343016309336528788598977672471811112612648564702),(136,646213881452151084840777441272824463639224026326562593702053336091245008530697543857882979612949110566112345975332183899287026485016542)]),
  (645508897545279710939861456969549417665809865306985605097704344855018547723691048082165163643440661222183168078588238813170880056514494,[(137,645508897545279710939861456969549418212622546502738586190829901634423889061983405805468272749883312824671417878432219619049174312277950),(144,645508897545279710939861456969549426414812764439033302587713253325504009136368771655014909346523086861995164876091931707223588148729790)]),
  (645508897577010397434405513557417387599080549088864173288079133793416178064434799672716203682860351083994330205098664920050072355198910,[(138,645508897577010397434405513557417388145893230284617154381204690572821519402727157396019312789303002686482580004942645725928366610962366),(145,645508897577010397434405513557417396348083448220911870778088042263901639477112523245565949385942776723806327002602357814102780447414206)]),
  (645504738670304376140292870300002275165312872158457029280933860449893424711758471667229986257604964335766959874514867176930646340523966,[(139,645504738670304376140292870300002275712125553354210010374059417229298766050050829390533095364047615938255209674358847982808940596287422),(146,645504738670304376140292870300002283914315771290504726770942768920378886124436195240079731960687389975578956672018560070983354432739262)]),
  (645504738670317287271474280146783150009684926520569150314069217922074502622938888181478304202873978939636145940081678627683902713354174,[(140,645504738670317287271474280146783150556497607716322131407194774701479843961231245904781413309316630542124395739925659433562196969117630),(147,645504738670317287271474280146783158758687825652616847804078126392559964035616611754328049905956404579448142737585371521736610805569470)]),
  (73762214535042196811437173368323166009736574483888250163232477281811531820455376475693165893838592738750079056076399751282298490574782,[(141,73762214535042196811437173368323166556549255679641231256358034061216873158747734198996275000281244341238328855920380557160592746338238),(148,73762214535042196811437173368323174758739473615935947653241385752296993233133100048542911596921018378562075853580092645335006582790078)]),
  (73762225365783191204558490247069256051217904630492020451013946967484219052101649936303869684710587974808228368434542110984907902539710,[(142,73762225365783191204558490247069256598030585826245001544139503746889560390394007659606978791153239577296478168278522916863202158303166),(149,73762225365783191204558490247069264800220803762539717941022855437969680464779373509153615387793013614620225165938235005037615994755006)]),
  (73762225365299671101113668866161529814443733575374742998155385305687980244540631918414774919968246820117765971347072083545709779736510,[(143,73762225365299671101113668866161530361256414771127724091280942085093321582832989641717884026410898422606015771191052889424004035499966),(150,73762225365299671101113668866161538563446632707422440488164293776173441657218355491264520623050672459929762768850764977598417871951806)]),
  (290720974843206390460164861761975719345388139807781506798034813868198107339498997182199932761329464019900911529984538470097552117986975,[(151,290726520182594632089884018590344006606420375073438220617436268386170019258699323880052230923026975504033605912094422888997798577829535),(152,654140336991009835734826765705977987615834182542946499125031027017328434072782674291901676331096550005258671932805589048621441443821215),(153,290726520182594632089884018590344023010800810946027653411202971768330259407470055579145504116306523578681099907413847065346626250733215),(154,654140336991009835734826765705978004020214618415535931918797730399488674221553405990994949524376098079906165928125013224970269116724895)]),
  (430012270193830433753919780282299292874477407886614058040179621836645327592627366254455209355059672069341154724898151306832496354244574,[(155,430012270193830433753919780282299292874477407886614058040179621836645327592627366254455209355060012351708075663361614681439928122456030),(161,430012270193830433753919780282299292874477407886614058040179621836645327592627366254455209377360417267871777866433869579480857860224990)]),
  (645149866644089304585834919555317856081925283357471052055282711715730168114357261907531441596731196435924484623290996699821677183875038,[(156,645149866644089304585834919555317856081925283357471052055282711715730168114357261907531441596731536718291405561754460074429108952086494),(162,645149866644089304585834919555317856081925283357471052055282711715730168114357261907531441619031941634455107764826714972470038689855454)]),
  (646213889575213923548365023734379824820513359393055365971191819770854620870116844524744933522038413392632614823275824276725788525049822,[(157,646213892282899171713223285041424926522743538530200947392887693960776086314082965428676206022013759636073342497472892105828895907493854),(158,646214582742637453752079918337925860591439218502324209925335612390749774525443795931150693515640279709894060109542028002226177536800734),(163,646214582742637453752079918337925860591439218502324209925335612390749774525443795931150693537940684626057762312614282900267107274569694)]),
  (646214571911888691056423951363570986342459983102216074690286750792013357057965963756858519139519504995888352541962294317916770753165278,[(159,646214571911888691056423951363570986342459983102216074690286750792013357057965963756858519139519845278255273480425757692524202521376734),(164,646214571911888691056423951363570986342459983102216074690286750792013357057965963756858519161820250194418975683498012590565132259145694)]),
  (646214571911889366879634074569325389505729488362422101123087750387206355591813008343385443868932909793862346339022808943070170041661406,[(160,646214571911889366879634074569325389505729488362422101123087750387206355591813008343385443868933250076229267277486272317677601809872862),(165,646214571911889366879634074569325389505729488362422101123087750387206355591813008343385443891233654992392969480558527215718531547641822)]),
  (622623138096342560840877915624893092797160935575896725501699606876910474269882318456015891286322732581331402425436142488507106631220887,[(166,622978045232560521472620475254553610915661157795835992866713176643072076685213680343627553010428298941339002465199658853697631876152983),(167,622978061478672010461770043096824221129042232618709481396888421782600869349010405767215188010278334707781842879601285580671685561548439),(168,713477984048663918489259914224983862995826463936102645880277630154333316171989300679652317625667414770437851590979871438195348387528343),(169,713478000294775407478409482067254473209207538758976134410452875293862108835786026103239952625517450536880692005381498165169402072923799),(175,713477984048663918489259914224983862995826463936102645880277630154333316171989300679652329043474731846253379563974379235151374125235863),(176,713478000294775407478409482067254473209207538758976134410452875293862108835786026103239964043324767612696219978376005962125427810631319)]),
  (714187787490473152392180806189573974015335814934828298635688435966500488372835296577536149265934212812900670134076186097384768145063575,[(170,714187787490473152392180806189573974015335814934828298635688435966500488372835296577536149266108437384764190627369433896389833469329047),(177,714187787490473152392180806189573974015335814934828298635688435966500488372835296577536160683915754460579718600363941693345859207036567)]),
  (614108702695337244784280336307920494997394979342183969120007652836661601295789970715269742287945083951103706975637604571422162035539607,[(171,614463609831555205416022895937581013115895201562123236485021222602823203711121332602881404012050650311111307015401120936612687280471703),(172,614463626077666694405172463779851623329276276384996725015196467742351996374918058026469039011900686077554147429802747663586740965867159),(173,704963548647658602432662334908011265196060507702389889498585676114084443197896952938906168627289766140210156141181333521110403791847063),(174,704963564893770091421811902750281875409441582525263378028760921253613235861693678362493803627139801906652996555582960248084457477242519),(178,704963548647658602432662334908011265196060507702389889498585676114084443197896952938906180045097083216025684114175841318066429529554583),(179,704963564893770091421811902750281875409441582525263378028760921253613235861693678362493815044947118982468524528577468045040483214950039)]),
  (718836883303022639302109612635802303393022614667221437485219173191665351691768636748740508016501164218518565309043384857375007711946686,[(180,718836883303022639302109612635873975224772304401959275638197363408565244347680145533857307667732005558396330459295572937159699139651518),(182,718836883303022639302109612636949052701017650423026847932870216662063634186352777310609302436194625656562807713078394133930070555223998)]),
  (718836883303021701455557907584903927977058252891825997944330521339603218607685443128295500834106043819965419430510340630406825808226238,[(181,718836883303021701455557907584975599808807942626563836097308711556503111263596951913412300485336885159843184580762528710191517235931070),(183,718836883303021701455557907586050677285053288647631408391981564810001501102269583690164295253799505258009661834545349906961888651503550)]),
  (37956110224602118817504176655861803369449093573494228380226823375007626853503635535250564663230597359073340134324664715635588380220350,[(184,39377103442839036433038113925235133767460267574624334375001694160072620273754018667058551557509341492113564700710243182522118389095358),(185,130230557644942837344273800704143629019813719442001404001900383817862223977274856270020912909526735117419831205888034722428029105593278),(186,401376858707252624499595869806956142088121492135690946429259508205117578220856500011157610018465804808508961203831093520512984434596798),(187,492230312909356425410831556585864637340474944003068016056158197862907181924377337614119971370483198433815227709008885060418895151094718),(193,39377103442839036433038113925235133767460267574624334375001694160072620273754018667059282297177634344307354972358742187707765602376638),(194,130230557644942837344273800704143629019813719442001404001900383817862223977274856270021643649195027969613621477536533727613676318874558)]),
  (37956110182294536824778767872037843458421515197656137459727104790477453065845300033292025625278650720924853581830641492270850154945470,[(188,39377103400531454440312705141411173856432689198786243454501975575542446486095683165100012519557394853965078148216219959157380163820478),(189,130230557602635255351548391920319669108786141066163313081400665233332050189616520768062373871574788479271344653394011499063290880318398),(190,401376858664945042506870461023132182177093913759852855508759789620587404433198164509199070980513858170360474651337070297148246209321918),(191,492230312867048843418106147802040677429447365627229925135658479278377008136719002112161432332531251795666741156514861837054156925819838),(195,39377103400531454440312705141411173856432689198786243454501975575542446486095683165100743259225687706158868419864718964343027377101758),(196,130230557602635255351548391920319669108786141066163313081400665233332050189616520768063104611243081331465134925042510504248938093599678)]),
  (705169268581285838481164931414995472520124021843864501539937120277287929748717536685910167710523777870403546314914768898573980240698302,[(192,705169268581285838481164931414995472520124021843864501539937120277287929748717536685910167721674150469668857885682628034898160993688510),(197,705169268581285838481164931414995472520124021843864501539937120277287929748717536685910898461342443321862648157331127040083808206969790)]),
  (515289913580129518903282705045410064051127391187980535414254393886123172081415899934211893808442174237955752024248792177729235791112062,[(198,515289913580129518903282705045410064051127391187980535414254393886123172081415899934211893811229767387772079916940756961810280979359614),(208,515289913580129518903282705045410064051127391187980535414254393886123172081415899934212076496146840600820527484852881713106692782679934)]),
  (688127212405543837468702649848164321535829779513820686389344995853044640305437554170272977582016519516471936470839942664809625841821566,[(199,688127212405543837468702649848164321535829779513820686389344995853044640305437554170272977584804112666288264363531907448890671030069118),(209,688127212405543837468702649848164321535829779513820686389344995853044640305437554170273160269721185879336711931444032200187082833389438)]),
  (20909908548782456570583606357810054905163130523147279686303861470189117008535393454439733182991619831358101834344845091846737589954430,[(200,21270355609018162502328800201748655786609867342946135841076023815669017778550124785434929858572751126327090584461792340265549418719102),(201,111770294425121559518968239172178907866775173483212788854640477326930257265325745121459694473811866955425939710242004924763265930094462),(202,384684172417433366147271547317382636796023674812454414348670782446827432592633475197284375266642325627552156605172958499889192284710782),(203,475184111233536763163910986287812888876188980952721067362235235958088672079409095533309139881881441456651005730953171084386908796086142),(210,21270355609018162502328800201748655786609867342946135841076023815669017778550124785435112543489824339375538152373917091561961222039422),(211,384684172417433366147271547317382636796023674812454414348670782446827432592633475197284557951559398840600604173085083251185604088031102)]),
  (20909908538205561072402254161854064927406235929187756956178931824056573561620809578950098423503633172794535857196619466355021095364478,[(204,21270355598441267004147448005792665808852972748986613110951094169536474331635540909945295099084764467763524607313566714773832924129150),(205,111770294414544664020786886976222917889018278889253266124515547680797713818411161245970059714323880296862373733093779299271549435504510),(206,384684172406856470649090195121426646818266780218494891618545852800694889145718891321794740507154338968988590628024732874397475790120830),(207,475184111222959867665729634091856898898432086358761544632110306311956128632494511657819505122393454798087439753804945458895192301496190),(212,21270355598441267004147448005792665808852972748986613110951094169536474331635540909945477784001837680811972175225691466070244727449470),(213,384684172406856470649090195121426646818266780218494891618545852800694889145718891321794923192071412182037038195936857625693887593441150)]),
  (485668521143374858010256950549424518457393446387031062737047586996036966278494931165081960307550748667764254214943994236618280894578139,[(214,486378327292755034779167285887753593251202732884948529507943484392395560089082309798745065557950097040586523401188094165071556748623323),(215,667378204924961828812446163828614097411533345165481835535072391414918039062633550470794594788428328698784221652748519334066989771374043),(216,667555653077700312798600921029354153066323098001160306374187427918155909382366989606737880650443987670708647954516444708168368503242203),(224,486378327292755034779167285889903748203693424927083674097289190899392339766427573352249055094875337236919477908753736558612299579768283)]),
  (485668521143209594018097866921362706113990994909000445194389384530329815679238449341658706972435709481051311310092233632011200069746139,[(217,486378327292589770787008202259691780907800281406917911965285281926688409489825827975321812222835057853873580496336333560464475923791323),(218,667378204924796564820287080200552285068130893687451217992414188949210888463377068647371341453313289512071278747896758729459908946542043),(219,667555653077535048806441837401292340722920646523129688831529225452448758783110507783314627315328948483995705049664684103561287678410203),(225,486378327292589770787008202261841935860290973449053056554630988433685189167171091528825801759760298050206535003901975954005218754936283)]),
  (616982160521033055356021989110894682193719341233873787088071075686730323282830018839821290996704504340525412495175270515442799427304923,[(220,616982160521033055356021989111038025857218720703349463394027456120530108594653036410054890299166187020280942795679646675012182282714587),(226,616982160521033055356021989113188180809709412745484607983373162627526888271998299963558879836091427216613897303245289068552925113859547)]),
  (616982160521035637605899474792583148011585004538218015487175110100256997510943401367914750884711671234087950013768630193368815367994843,[(221,616982160521035637605899474792726491675084384007693691793131490534056782822766418938148350187173353913843480314273006352938198223404507),(227,616982160521035637605899474794876646627575076049828836382477197041053562500111682491652339724098594110176434821838648746478941054549467)]),
  (622426987799742652543372322951871168835861792531959559452094281544288710220163713965361821266659264418751847886268159423521222519799259,[(222,622426987799742652543372322952014512499361172001435235758050661978088495531986731535595420569120947098507378186772535583090605375208923),(228,622426987799742652543372322954164667451851864043570380347396368485085275209331995089099410106046187294840332694338177976631348206353883)]),
  (669217844146533515014301183100392041530102662644916782373313466947313417256626077568716898657891320025906408194851403073572392922889691,[(223,669217844146533515014301183100535385193602042114392458679269847381113202568449095138950497960353002705661938495355779233141775778299355),(229,669217844146533515014301183102685540146092734156527603268615553888109982245794358692454487497278242901994893002921421626682518609444315)]),
  (486938959108225351683467804046770331901506611858888273743546556667161369895034618345660197381042290819608428928862781629096498338577883,[(230,486941731777919472498327382461097818648709427765439325866078107580541769828165441541516836657910077638942056620578119192237710168145371),(231,668648640182127074320798756018914809153416331500193465119875486896120977235207116747441559361944864889554589630933702272049531601141211),(238,486941731777919472498327382463247973601200119807574470455423814087538549505510705095020826194835317835275011128143761585778452999290331)]),
  (486938959108224706120998432626348215447040187884533980496723756332908975311852205191268449429156316775001505169765287668292312647974363,[(232,486941731777918826935858011040675702194243003791085032619255307246289375244983028387125088706024103594335132861480625231433524477541851),(233,668648640182126428758329384598492692698949907525839171873052686561868582652024703593049811410058890844947665871836208311245345910537691),(239,486941731777918826935858011042825857146733695833220177208601013753286154922328291940629078242949343790668087369046267624974267308686811)]),
  (617545565005955065454895886533434191138384466269301173348679800154029484599968516798903973029955325405984119020554348557144144096378331,[(234,617545565005955065454895886533577534801883845738776849654636180587829269911791534369137572332417008085739649321058724716713526951787995),(240,617545565005955065454895886535727689754374537780911994243981887094826049589136797922641561869342248282072603828624367110254269782932955)]),
  (617545565005955075541809470461878286707985504143900459180661406409252178265330742004416498563868918400822986440896812582686648891719131,[(235,617545565005955075541809470462021630371484883613376135486617786843051963577153759574650097866330601080578516741401188742256031747128795),(241,617545565005955075541809470464171785323975575655511280075963493350048743254499023128154087403255841276911471248966831135796774578273755)]),
  (623575910096589580509288118372621693734201086645729494292386462261055522070654318968499815566548661007520207753867281974545034082368987,[(236,623575910096589580509288118372765037397700466115205170598342842694855307382477336538733414869010343687275738054371658134114416937778651),(242,623575910096589580509288118374915192350191158157340315187688549201852087059822600092237404405935583883608692561937300527655159768923611)]),
  (668831189400811684892716969439216594166193633407465917208017981271662363760155817992307892175653763387781517144396665367974161546067419,[(237,668831189400811684892716969439359937829693012876941593513974361705462149071978835562541491478115446067537047444901041527543544401477083),(243,668831189400811684892716969441510092782183704919076738103320068212458928749324099116045481015040686263870001952466683921084287232622043)]),
  (716117215126545956230792723540210149037793843675054603855497005081177970939495294020708272207788997839285288823474788706910987079302615,[(244,716117215126545956230792723540210149037793843675054603855497005081177970939495294020708272218939370438550600394242647843235167832292823),(253,716117215126545956230792723540210149037793843675054603855497005081177970939495294020709002958607663290744390665891146848420815045574103)]),
  (700113366667462580922152173543802681835890891953869292021271326453742489811318994246377963750072505923933871330657586023094746850704855,[(245,700113366667462580922152173543802681835890891953869292021271326453742489811318994246377963761222878523199182901425445159418927603695063),(254,700113366667462580922152173543802681835890891953869292021271326453742489811318994246378694500891171375392973173073944164604574816976343)]),
  (600199437136869331215927147278765831266426741614419142512561736222365498970018433123644825382914601804261698332652447105097723176467927,[(246,600199437136869331215927147278765831266426741614419142512561736222365498970018433123644825394064974403527009903420306241421903929458135),(255,600199437136869331215927147278765831266426741614419142512561736222365498970018433123645556133733267255720800175068805246607551142739415)]),
  (600475974215861220968147203567374210866889180546831921227459894233341422677841688425428885005744720672925873261946339576937616248847831,[(247,600475974215861220968147203567374210866889180546831921227459894233341422677841688425428885016895093272191184832714198713261797001838039),(256,600475974215861220968147203567374210866889180546831921227459894233341422677841688425429615756563386124384975104362697718447444215119319)]),
  (646512659362405201244572088022482924398950110514094978480164009869116024785576354432843480966780202710425383171300529214180770906553815,[(248,646512659362405201244572088022482924398950110514094978480164009869116024785576354432843480977930575309690694742068388350504951659544023),(257,646512659362405201244572088022482924398950110514094978480164009869116024785576354432844211717598868161884485013716887355690598872825303)]),
  (608240178742128710277308434280927422291103586620111359214844418471899906689907430003145080150795098692887808071438121954250313730801111,[(249,608240178742128710277308434280927422291103586620111359214844418471899906689907430003145080161945471292153119642205981090574494483791319),(258,608240178742128710277308434280927422291103586620111359214844418471899906689907430003145810901613764144346909913854480095760141697072599)]),
  (622247960894589439480330974907024298699165528649802958385046859652514635085505598674708142414952560827526789557277487633085894338985431,[(250,622247960894589439480330974907024298699165528649802958385046859652514635085505598674708142426102933426792101128045346769410075091975639),(259,622247960894589439480330974907024298699165528649802958385046859652514635085505598674708873165771226278985891399693845774595722305256919)]),
  (622480044889495722499004265764961168741470676030664183590494657635891412798553448863241968539858630229082272853412760743577542109085143,[(251,622480044889495722499004265764961168741470676030664183590494657635891412798553448863241968551009002828347584424180619879901722862075351),(260,622480044889495722499004265764961168741470676030664183590494657635891412798553448863242699290677295680541374695829118885087370075356631)]),
  (667862541431468250741047469024359876367049407283506652011921200511840417497070033421045735842737892461688777077716613322958177593900503,[(252,667862541431468250741047469024359876367049407283506652011921200511840417497070033421045735853888265060954088648484472459282358346890711),(261,667862541431468250741047469024359876367049407283506652011921200511840417497070033421046466593556557913147878920132971464468005560171991)]),
  (692164121681963397251444655336040642860931258826849228571754071375096114381784036866971532664656216117228878253493720985135734314679767,[(262,692164121681963397251444655336040642860931258826849228571754071375096114381784036866971532670231402416861534038877650553297824691174871),(272,692164121681963397251444655336040642860931258826849228571754071375096114381784036866971898040065548842958429174701900055890648297815511)]),
  (708101428099151809125147436740961499922616062213993323683579161583269057866091514682516705285576487787991232184169403870211863205559767,[(263,708101428099151809125147436740961499922616062213993323683579161583269057866091514682516705291151674087623887969553333438373953582054871),(273,708101428099151809125147436740961499922616062213993323683579161583269057866091514682517070660985820513720783105377582940966777188695511)]),
  (597418592474980992550429888502171098574256754438340198678394421264034314582341671978653330818831172085666832219337647874463321823296983,[(264,600257806241760706966638184626733616286575666003525034851368992354583686801534632616646264616256997313271216604746054700178281737403863),(265,608775447542099850215263073000421169423532400699079543370292705626231803459113514530625065991808914097186402404819486472836890350239191),(274,600257806241760706966638184626733616286575666003525034851368992354583686801534632616646629986091143739368111740570304202771105344044503)]),
  (646615441452651583171938440746611316300237275924455010347465509830173089011242137612985557155247952253961399376694201187563245425049047,[(266,646615441452651583171938440746611316300237275924455010347465509830173089011242137612985557160823138553594055162078130755725335801544151),(275,646615441452651583171938440746611316300237275924455010347465509830173089011242137612985922530657284979690950297902380258318159408184791)]),
  (600423437526102981801126287695370312036247968377024729639194007532377510572868486660790009165688891468447210866257166855642752011386327,[(267,600423437526102981801126287695370312036247968377024729639194007532377510572868486660790009171264077768079866651641096423804842387881431),(276,600423437526102981801126287695370312036247968377024729639194007532377510572868486660790374541098224194176761787465345926397665994522071)]),
  (608187642074637221496428563325236187393645765243102775062678652381091928788702689974614427848687995094737468877448057615252702061575639,[(268,608187642074637221496428563325236187393645765243102775062678652381091928788702689974614427854263181394370124662831987183414792438070743),(277,608187642074637221496428563325236187393645765243102775062678652381091928788702689974614793224097327820467019798656236686007616044711383)]),
  (656099503681206588753698863645173089165606704476151599874603308017642453048223476938999757613084483624437616679858168832850542603451863,[(269,656099503681206588753698863645173089165606704476151599874603308017642453048223476938999757618659669924070272465242098401012632979946967),(278,656099503681206588753698863645173089165606704476151599874603308017642453048223476939000122988493816350167167601066347903605456586587607)]),
  (656552525653925412122916206680257333646239293823257885206832346231926225910022095632688666043977491334764924949123227974839163175222743,[(270,656552525653925412122916206680257333646239293823257885206832346231926225910022095632688666049552677634397580734507157543001253551717847),(279,656552525653925412122916206680257333646239293823257885206832346231926225910022095632689031419386824060494475870331407045594077158358487)]),
  (611037380081224834137176935906119467231844513589239006999323979047371315983255423900642466789728403338089715301313691351179950372601303,[(271,611037380081224834137176935906119467231844513589239006999323979047371315983255423900642466795303589637722371086697620919342040749096407),(280,611037380081224834137176935906119467231844513589239006999323979047371315983255423900642832165137736063819266222521870421934864355737047)])]
end Roots88
end

-- phase88/Atlas88.lean
section
namespace Atlas88
open Facet86 Swap87 Core75 Groups86 Views87 Masks86 Roots88
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
def rows (sixth:Bool):=if sixth then row6 else row4
def ids (sixth:Bool):=(rows sixth).flatMap fun g=>g.2.map Prod.fst
theorem four:(ids false).Perm (List.range 184):=by decide +kernel
theorem six:(ids true).Perm (List.range 281):=by decide +kernel
def valid (g:Group):=g.2.all (fun m=>(m.2 &&& g.1)==g.1)
theorem checked:∀b:Bool,(rows b).all valid=true:=by decide +kernel
theorem inclusion (b:Bool)(g:Group)(h:g∈rows b)(m:Nat×Nat)(u:m∈g.2):sub false m.2 g.1:=by
  have a:=List.all_eq_true.mp (checked b) g h
  have q:=eq_of_beq (List.all_eq_true.mp a m u)
  intro d y v
  have z:=congrArg (fun x:Nat=>x.testBit (64*d.val+y.val)) q
  simpa only [number,Bool.false_eq_true,↓reduceIte,Nat.testBit_and,v,Bool.and_true]using z
def counts (a b c d:Nat)(i:Fin 7):Nat:=([38,40,a,b,c,d,51]:List Nat)[i.val]!
def target₀ (sixth:Bool):=if sixth then counts 41 42 42 43 else counts 41 41 42 44
def profile (sixth:Bool)(g:Graph):=size g=target₀ sixth ∧ joins g=85
theorem transfer (b:Bool)(a0:Group)(p:a0∈rows b)(m0:Nat×Nat)(u0:m0∈a0.2)
  (g:Graph)(h:codes g m0.2)(a:profile b g)(ok:free g):
  profile b (withFar g a0.1) ∧ free (withFar g a0.1):=by
  let base:=a0.1
  have s:=inclusion b a0 p m0 u0
  change profile b (withFar g base) ∧ free (withFar g base)
  have inc (x:Nat)(hx:x<256)(d:Axis)(u:on (withFar g base) x d=true):
      on g x d=true:=by
    by_cases t:(addr x d)/8≥128 ∧ (addr x d)%8≠7
    · let i:=toDir d
      let y:=toSlot (addr x d)
      have z:addr x d=addr (128+lower i y) (emb i):=reverse ⟨x,hx⟩ d t
      unfold on at u ⊢
      rw [z]at u ⊢
      exact (h i y).trans (s i y ((physical _ _ i y).symm.trans u))
    unfold on withFar at u
    dsimp only at u
    rw [if_neg t]at u
    exact u
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [←a.1]
    funext d
    apply totalCong
    intro y _
    rw [keep _ _ _ (column d y).1]
  · rw [←a.2]
    apply totalCong
    intro x hx
    rw [keep _ _ _ (List.mem_range.mp hx)]
  intro x hx i j ne u
  exact ok x hx i j ne ⟨inc x hx i u.1,inc x hx j u.2.1,
    inc _ (geometry ⟨x,hx⟩ i).2.1 j u.2.2.1,inc _ (geometry ⟨x,hx⟩ j).2.1 i u.2.2.2⟩

def atlas (b:Bool)(G:Graph):=∃H,Nonempty (Facet86.Move G H) ∧ profile b H ∧
   ∃g∈rows b,∃m∈g.2,codes H m.2
def tests (b:Bool):=∀g∈rows b,∀m∈g.2,∀G:Graph,profile b G→codes G m.2→
    (profile b (withFar G g.1) ∧ free (withFar G g.1))→¬free G
theorem forbidden (b:Bool)(G:Graph)(f:free G)(cover:profile b G→atlas b G)
  (verified:tests b):¬profile b G:=by
  intro a
  obtain ⟨H,⟨w⟩,n,g,h,m,u,q⟩:=cover a
  have c:=Facet86.moveFree G H w f
  exact verified g h m u H n q (transfer b g h m u H q n c) c
end Atlas88
end

-- phase87/Roots87.lean
section
namespace Roots87
open Masks86
set_option maxRecDepth 24000
def row1:List Group:=[
  (447758377914190402904273705215104762070299126117542622978790902953967515513289775907597737172462277435929670215182571570262539287508958,[(0,447758377914190402904273705215104762070299126117542683687193785008000981746474364142563569747675997815289709334320375911021451950274526),(1,447758377914190402904273705215104762070299126117558164329928708786534871208544364058850876427174694552099684714460482804544180955494366)]),
  (446396563908961384788300890758726194977192656765046791835043158158139133497916734402177518444528905004987090682234666851664549174427006,[(2,446396563908961384788300890758726194977192656765046791835043158158139136788925849044589602754467270119688100647706398118824275871645054),(9,446396563908961384788300890758726194977192656765046791835043158158139975996250082859671101788750374368445641842997871244554583662247294)]),
  (447161820700006053974835925609698134359425768727386364381576649001323921470157194333181059811321170574165173628161994335818190382022014,[(3,447161820700006053974835925609698134359425768727386364381576649001323924761166308975593144121259535688866183593633725602977917079240062),(10,447161820700006053974835925609698134359425768727386364381576649001324763968490542790674643155542639937623724788925198728708224869842302)]),
  (670704222505239388837298191780819759558963460462571379311305691925137335121832353283560919440252648705162232874303432324079669200403838,[(4,670704222505239388837298191780819759558963460462571379311305691925137338412841467925973003750191013819863242839775163591239395897621886),(11,670704222505239388837298191780819759558963460462571379311305691925138177620165701741054502784474118068620784035066636716969703688224126)]),
  (594032107329282420208622543217353147860008645299137923673524154351211054155616291092004664935476025233016164296160177632652327846264190,[(5,599710708154697731591967859117364692227377933206824807008009244687283590298843064862004056827516049712384262548631548502641032929590654),(6,616745990755376018089217635864739798501291402597933824045856671230579823614000828689961659578619883280214634148778412047958250155261310),(12,599710708154697731591967859117364692227377933206824807008009244687284429506167298677085555861799153961141803743923021628371340720192894),(13,599710881446553614142896582768251201170109397984142017996545192842258217919999036528686995860199535469865434830873706716094580031077758)]),
  (594032453912994185310479981124955834650105288498413694273210511876881276984672304504673996595791635473436701267368375805449510389136766,[(7,599710881446553614142896573374080870074743111628783366619159654057980024714067340423071948489431278444081168432889061587714976161578366),(8,616746164047231900640146350121455976348656581019892383657007080601276258029225104251029551240535112011911540033035925133032193387249022),(14,599710881446553614142896573374080870074743111628783366619159654057980863921391574238153447523714382692838709628180534713445283952180606)]),
  (413687812652814473798079899798124057039936057373957773649439819629468712411019932773540957726068660119961312181487309714486557098764251,[(15,413687812658102921548401888589739379504198225692585071821556951437779369006399767338397281067883894182839073579405843751445656627963867),(16,436401522787052189127746268794624198738487349895436523741639270407897156397748206112450260636087491923095180100820932115668426062424027),(31,413687812658102921548401888589739379504198225692600552464291875216313258468469767254684587747382590919649048959545950644968385633183707)]),
  (447758377891841029027371325478730186937645869623926921372796080929764706602565006485576698352457255244789498542727774653868439412533211,[(17,447758377891841029027371325478730186937645869623926982081198962983798172835749594720542530927670975624149537661865578994627352075298779),(32,447758377891841029027371325478730186937645869623942462723933886762332062297819594636829837607169672360959513042005685888150081080518619)]),
  (416072308425816486160995944375578048379225160141702884226325639336911613210846189455849476681216852054019294610587816727674630149367771,[(18,416072308425816486160995944375578048379225160141702944934728521390945079444030777690815309256430572433379333729725621068433542812133339),(33,416072308425816486160995944375578048379225160141718425577463445169478968906100777607102615935929269170189309109865727961956271817353179)]),
  (413687812652812982629155199778827431594506336568412116825396998648004383235235171711080589492440818154593165307580205271997839635769307,[(19,413687812658101430379477188570442754058768504887039414997514130456315039830615006275936912834256052217470926705498739308956939164968923),(20,436401522787050697958821568775327573293057629089890866917596449426432827221963445049989892402459649957727033226913827673179708599429083),(34,413687812658101430379477188570442754058768504887054895640249054234848929292685006192224219513754748954280902085638846202479668170188763)]),
  (447760589361384320977151808298254298886214073803411893176739088083768495952544378073150582881061456162130469556526402184967653737490395,[(21,447760589361384320977151808298254298886214073803411953885141970137801962185728966308116415456275176541490508675664206525726566400255963),(35,447760589361384320977151808298254298886214073803427434527876893916335851647798966224403722135773873278300484055804313419249295405475803)]),
  (416072308425815003148286529459395141752953114363296091299591865186685546725696297000722438559090525536796146552782111417766225844758491,[(22,416072308425815003148286529459395141752953114363296152007994747240719012958880885235688271134304245916156185671919915758525138507524059),(36,416072308425815003148286529459395141752953114363311632650729671019252902420950885151975577813802942652966161052060022652047867512743899)]),
  (447760589361384319282865541972553620789699068122384085279639645986697827631144198738085176187070835353055060130037118523470984016422875,[(23,447760589361384319282865541972553620789699068122384145988042528040731293864328786973051008762284555732415099249174922864229896679188443),(37,447760589361384319282865541972553620789699068122399626630777451819265183326398786889338315441783252469225074629315029757752625684408283)]),
  (447758377855933232486292486596866409015549117986890328042864890319766757711068577172985625874519176519455223334720841364711131190257627,[(24,447758377855933232486292486596866409015549117986890388751267772373800223944253165407951458449732896898815262453858645705470043853023195),(38,447758377855933232486292486596866409015549117986905869394002696152334113406323165324238765129231593635625237833998752598992772858243035)]),
  (447758236213674949719896658794669468362412325610166539943251117564026048074358756498459672677507602856066634794138122661147771391567835,[(25,447758236213674949719896658794669468362412325610166600651653999618059514307543344733425505252721323235426673913275927001906684054333403),(39,447758236213674949719896658794669468362412325610182081294388923396593403769613344649712811932220019972236649293416033895429413059553243)]),
  (447756154182904014320131661346860300714360995254400211333654100526098194512638288286876989211406684959374122674687146563745933323790299,[(26,447756154182904014320131661346860300714360995254400272042056982580131660745822876521842821786620405338734161793824950904504845986555867),(40,447756154182904014320131661346860300714360995254415752684791906358665550207892876438130128466119102075544137173965057798027574991775707)]),
  (447223801591678242698197225889396582546824213838406043725652435734081789376164635530555771275038359197573207846376487813709106635466715,[(27,447223801591678242698197225889396582546824213838406104434055317788115255609349223765521603850252079576933246965514292154468019298232283),(41,447223801591678242698197225889396582546824213838421585076790241566649145071419223681808910529750776313743222345654399047990748303452123)]),
  (447758236213673456856685673734723458341484064379294569557079417585520738963999846402208968352598471199587044642390341178536781921773531,[(28,447758236213673456856685673734723458341484064379294630265482299639554205197184434637174800927812191578947083761528145519295694584539099),(42,447758236213673456856685673734723458341484064379310110908217223418088094659254434553462107607310888315757059141668252412818423589758939)]),
  (447223801591676751529272357435561598790542680334173835916344682652884655681814147179571038465794497293880756310306842963589968600885211,[(29,447223801591676751529272357435561598790542680334173896624747564706918121914998735414536871041008217673240795429444647304348881263650779),(43,447223801591676751529272357435561598790542680334189377267482488485452011377068735330824177720506914410050770809584754197871610268870619)]),
  (447756154218810319692285781494478746712044491341592642174513034704028235441194382177132829987198929025872918672634540960612919552108507,[(30,447756154218810319692285781494478746712044491341592702882915916758061701674378970412098662562412649405232957791772345301371832214874075),(44,447756154218810319692285781494478746712044491341608183525650840536595591136448970328385969241911346142042933171912452194894561220093915)]),
  (131860970027234581420462279023680510640057261455886081826854066874843597467550216609824988872487623233824437914135353528978077622189534,[(45,177288390295710012079795017016680794037159846498843460594447204323633579302710503957008604021604766998980175238300839787101803801722334),(46,313570651101136304057793230995681644228467601627715596897226616670003445823972614580669426030435435541623148039475748149639541607087582),(50,177288390295710012079795017016680794037159846498843460594447204323640292961304374477660596295869600989040504800632624792944266126540254)]),
  (131858197357540460605602550302771070030493243333072283972110275846825318868522922385932723560987572164076111422595718280814885159288286,[(47,177291162965404132894654445124139639595002701250180414372853754254776529946298820984362418658916924208388043529183127346082269287136734),(48,313573423770830424872652659103140489786310456379052550675633166601146396467560931608023240667747592751031016330358035708620007092501982),(51,177288390295710012079794866709955496511299264813105038556278583775202628983584885879391370958775654058870275700303950948352902637796830),(52,177291162965404132894654445124139639595002701250180414372853754254783243604892691505014410933181758198448373091514912351924731611954654)]),
  (655797689766437309488648781619638911860964746498914437825041577992699675161748847780277984406713253118967893205071078074546573355236830,[(49,655797689766437309488648781619638911860964746498914437825041577992699701489821764919574658886220174036575972928844928211824386932981214),(53,655797689766437309488648781619638911860964746498914437825041577992706415148415635440226651160485008026636302491176713217666849257799134)]),
  (65236796104573211412814165687150939159777640432907971043087568982371837836145183742673306899703981441009179838927591562047173989756379,[(54,65236969396429093963742889338037448102509105210225182031623517137345652578049838733571421377611283867340890649652126787048226878385627),(62,65236969396429093963742889338037448102509105210225182031623517137352366236643709254223413651876117857401220211983911792890689203203547),(63,65239568774267332227673744101335082243481076869983346859662739461959192444119777028245013627881840488255686516244188108739278866476507)]),
  (110664216330741060067108367959953987891881939730843417357992298830327250759547565073319091700968824490101857013796198993231384653852123,[(55,110664389664904524620613001943763076548710751057178528056242245019518588399014190703341132311688236384575346054766571787833932473953755),(56,292374070696498665255368043582841630423023744679990143416900796780460887529801700895764968857317018306624198226087278701616087949635035),(64,110664389664904524620613001943763076548710751057178528056242245019525302057608061223993124585953070374635675617098356793676394798771675),(65,110666989042742762884543856707060710689682722716936692884281467344132128265084128998014724561958793005490141921358633109524984462044635)]),
  (653091596746437118358693371517238186534631388162045678747638874075039899670462910376260857022453867544483634728281512768053849138654683,[(57,653091596746437118358693371517238186534631388162045678747638874075039925998535827515557531501960788462091714452055362905331662716399067),(66,653091596746437118358693371517238186534631388162045678747638874075046639657129698036209523776225622452152044014387147911174125041216987)]),
  (65240405956699999199787523134633384608165689350646036695288486666927117069395476116117364108346644458915986558959182476837302840061403,[(58,65240405956699999199787523134633384608165689350646036695288486666927143397468393255414038587853565376524066282733032614115116417805787),(67,65240405956699999199787523134633384608165689350646036695288486666933857056062263776066030862118399366584395845064817619957578742623707)]),
  (110668646611498041806135157286459860040063210626600871455425289709519029219214719490416732746920571463038873527114497549642105308573147,[(59,110668646653805623808711067619382439754160557175618771165139287743736578444849607268837333359239601848788731481134185256521413817789915),(60,292378327685399764443466109258460993628473550798430386525797839504678877575637117461261169904868383770837583652454892170303569293471195),(68,110668646653805623808711067619382439754160557175618771165139287743743292103443477789489325633504435838849061043465970262363876142607835)]),
  (655797689812050128578458165844204496387755990356071845154741675984171373597190904475819961717470823915818384790281794715962507635715547,[(61,655797689812050128578458165844204496387755990356071845154741675984171399925263821615116636196977744833426464514055644853240321213459931),(69,655797689812050128578458165844204496387755990356071845154741675984178113583857692135768628471242578823486794076387429859082783538277851)]),
  (672244408243145044099000237623099448147047466035410204496725370056863715267638857065920781214701711233868397243026284993006370707847038,[(70,672244408243145044099000237623099448147047466035410265205128252110897181500823445300886613789915431613228436362164089333765283370612606),(72,672244408243145044099000237623099448147047466035425745847863175889431070962893445217173920469414128350038411742304196227288012375832446)]),
  (672245891208509398389809147916181445749779534821779158216318607586392388260555208964218179468830736720607340793447986089973866811996030,[(71,672245891208509398389809147916181445749779534821779218924721489640425854493739797199184012044044457099967379912585790430732779474761598),(73,672245891208509398389809147916181445749779534821794699567456413418959743955809797115471318723543153836777355292725897324255508479981438)]),
  (447757018635454833500155417382677432496924270900646498699025270175230630876506745303086024952892061997912126692180037362507945335449467,[(74,447757018635454833500155417382677432496924270900646559407428152229264097109691333538051857528105782377272165811317841703266857998215035),(75,447757018635454833500155417382677432496924270900662040050163076007797986571761333454339164207604479114082141191457948596789587003434875)]),
  (647278585532545018213242422025971007601280748924820675537913701112508519398188361378030842867295164383332464202782112568329286566393822,[(76,647278585532545018213242422025971007601280748924820675537913701112508520220940640038633863944779755662007716694150045385119218240698334),(77,647278585532545018213242422025971007601280748924820675537913701112508730022771698492404238703350531724197101992972913666551795188348894)]),
  (646211976423074542146652947843254248268849089217632258410729433141831777025551922160182227892141950811378826673553187505873844944353246,[(78,646211976423074542146652947843254248268849089217632258410729433141831777848304200820785248969626542090054079164921120322663776618657758),(81,646211976423074542146652947843254248268849089217632258410729433141831987650135259274555623728197318152243464463743988604096353566308318)]),
  (600241110186866183612435781586052773212822965014154698984908462987758889371640452490159024723416977258458310395903175110403615520307166,[(79,600241110186866183612435781586052773212822965014154698984908462987758890194392731150762045800901568537133562887271107927193547194611678),(82,600241110186866183612435781586052773212822965014154698984908462987759099996223789604532420559472344599322948186093976208626124142262238)]),
  (646213880433469161525268648083315707361083103764819232048862843688870752978942331521663926978432815615834656336577332572344057279133662,[(80,646213880433469161525268648083315707361083103764819232048862843688870753801694610182266948055917406894509908827945265389133988953438174),(83,646213880433469161525268648083315707361083103764819232048862843688870963603525668636037322814488182956699294126768133670566565901088734)]),
  (616763493138092190603494336991887147744031465815038489328654271703072534636939568553014401011107117839716705041758401365634922504371582,[(84,616763493138092190603494336991887147744031465815038504505754992216580901195235715611755859154910547934556714821542852450824650670062974),(88,616763493138092190603494336991887147744031465815042374666438723161214373560753215590827685824785222118759208666577879174205332921367934)]),
  (616763493140734608762900131724194309122594076127999428532473723783171978860960228556381523459317687294748741832625429704466727564066174,[(85,616763493140734608762900131724194309122594076127999443709574444296680345419256375615122981603121117389588751612409880789656455729757566),(89,616763493140734608762900131724194309122594076128003313870258175241313817784773875594194808272995791573791245457444907513037137981062526)]),
  (616763493138090288077625581821604230715628927969913585625433134281461496556522162790978819636159262163198487667581485998823909369953662,[(86,616763493138090288077625581821604230715628927969913600802533854794969863114818309849720277779962692258038497447365937084013637535645054),(90,616763493138090288077625581821604230715628927969917470963217585739603335480335809828792104449837366442240991292400963807394319786950014)]),
  (616763493140734511952170919870593228210068151618403466307964366637780661643926298482821846577217724032488143522344410599378080604470654,[(87,616763493140734511952170919870593228210068151618403481485065087151289028202222445541563304721021154127328153302128861684567808770162046),(91,616763493140734511952170919870593228210068151618407351645748818095922500567739945520635131390895828311530647147163888407948491021467006)]),
  (283097828999084258418223365991286875038795756159399743448007735321032711721540246807589878932676079986663142853692472776260849002986878,[(92,283097828999084258418223365991286875038795756159399758625108455834541078279836393866331337076479510081503152633476923861450577168678270),(100,283097828999084258418223365991286875038795756159403628785792186779174550645353893845403163746354184265705646478511950584831259419983230)]),
  (429358508511668367372415698743232862653826428016369615976905504872470072422646627810177830674533654503450188831064558357152199144750462,[(93,429358508511668367372415698743232862653826428016369631154006225385978438980942774868919288818337084598290198610849009442341927310441854),(101,429358508511668367372415698743232862653826428016373501314689956330611911346460274847991115488211758782492692455884036165722609561746814)]),
  (645632530024381251157761676076785216759145835647207255904026250524248700123423676351559779325596210070527333593973413838277843020004734,[(94,645632530024381251157761676076785216759145835647207271081126971037757066681719823410301237469399640165367343373757864923467571185696126),(102,645632530024381251157761676076785216759145835647211141241810701982390539047237323389373064139274314349569837218792891646848253437001086)]),
  (645632530024544585239734666395288566570457074071078740254227593981955659188851304334166263965039093811738896303728608033274317324008830,[(95,645632530024544585239734666395288566570457074071078755431328314495464025747147451392907722108842523906578906083513059118464045489700222),(103,645632530024544585239734666395288566570457074071082625592012045440097498112664951371979548778717198090781399928548085841844727741005182)]),
  (594038692324613963845801984456820518716743027124898515724121100693996017158471747438641300264027230362802171442771472387118089142910334,[(96,599717119858173392678218576705945554141380850255268203247170963388603128155153815773368625991531938313585638422604877987413556383825278),(97,616752402458851679175468353453320660415294319646377220285018389931899361470311579601326228742635771881416010022751741532730773609495934),(104,616752402458851679175468353453320660415294319646381090445702120876532833835829079580398055412510446065618503867786768256111455860800894)]),
  (594038692327259993121502128944972846104210264078764992392845516502977486006072074100680281540535075752367163699927275752269764141890942,[(98,599717119860819421953918721194097881528848087209134679915895379197584597002754142435407607268039783703150630679760681352565231382805886),(99,616752402461497708451168497941472987802761556600243696953742805740880830317911906263365210019143617270981002279907544897882448608476542),(105,616752402461497708451168497941472987802761556600247567114426536685514302683429406242437036689018291455183496124942571621263130859781502)]),
  (616757081437260827743375231010009960612801803562986311302660552475817372228371022881995281195721129137438972801568124298501289058090366,[(106,616757081437260827743375231010009960612801803562986326479761272989325738786667169940736739339524559232278982581352575383691017223781758),(110,616757081437260827743375231010009960612801803562990196640445003933959211152184669919808566009399233416481476426387602107071699475086718)]),
  (616757254729114884720552710693313703799695328100466973472840508119020188180918350992587032586898780733776847472887125685177661261725054,[(107,616757254729114884720552710693313703799695328100466988649941228632528554739214498051328490730702210828616857252671576770367389427416446),(111,616757254729114884720552710693313703799695328100470858810624959577162027104731998030400317400576885012819351097706603493748071678721406)]),
  (616757081437258947676649414135398431713342089636627364580000657311414416141371352203043440759436870796068744624541888847570253343735166,[(108,616757081437258947676649414135398431713342089636627379757101377824922782699667499261784898903240300890908754404326339932759981509426558),(112,616757081437258947676649414135398431713342089636631249917785108769556255065184999240856725573114975075111248249361366656140663760731518)]),
  (616757254729114830227578128392114609560707268058585924191151066682110850556595627764111332421352099527765650508799401932644196575722878,[(109,616757254729114830227578128392114609560707268058585939368251787195619217114891774822852790565155529622605660288583853017833924741414270),(113,616757254729114830227578128392114609560707268058589809528935518140252689480409274801924617235030203806808154133618879741214606992719230)]),
  (283095056456311070488374385294395506415489073815087912212336433592975372836434987129659411383461027435704669456265708954957115943665022,[(114,283095056456311070488374385294395506415489073815087927389437154106483739394731134188400869527264457530544679236050160040146844109356414),(122,283095056456311070488374385294395506415489073815091797550120885051117211760248634167472696197139131714747173081085186763527526360661374)]),
  (429361281308283098291051114011136073208030118169724245161160440450634858947737411802540690968981481525978750198830787855095627440307582,[(115,429361281308283098291051114011136073208030118169724260338261160964143225506033558861282149112784911620818759978615238940285355605998974),(123,429361281308283098291051114011136073208030118169728130498944891908776697871551058840353975782659585805021253823650265663666037857303934)]),
  (645628371083464795909645787505930799186711942659988383646822028584294227320251654794951400242927730711599399649155624853625407681707390,[(116,645628371083464795909645787505930799186711942659988398823922749097802593878547801853692858386731160806439409428940075938815135847398782),(124,645628371083464795909645787505930799186711942659992268984606480042436066244065301832764685056605834990641903273975102662195818098703742)]),
  (645628381914205788569078832146975560302172266311360793622519042689886666482396346978134795771367645259574207525889669810862890080386430,[(117,645628381914205788569078832146975560302172266311360808799619763203395033040692494036876253915171075354414217305674120896052618246077822),(125,645628381914205788569078832146975560302172266311364678960303494148028505406209994015948080585045749538616711150709147619433300497382782)]),
  (594032280621138302759551266868024641307491040872241605026024811341976801334426470171926880209432816830561826499853847269123862648700286,[(118,599710708154697731591967859117149676732128864002611292549074674036583912331108538506654205936937524781345293479687252869419329889615230),(119,616745990755376018089217635864524783006042333393720309586922100579880145646266302334611808688041358349175665079834116414736547115285886),(126,616745990755376018089217635864524783006042333393724179747605831524513618011783802313683635357916032533378158924869143138117229366590846)]),
  (594032453912994185310479981124740819154856219294200164637175220712673235749650745732994771871348045562258732384111360354197805880687998,[(120,599710881446553614142896573373865854579494042424569852160225083407280346746332814067722097598852753513042199363944765954493273121602942),(121,616746164047231900640146350121240960853407511815678869198072509950576580061490577895679700349956587080872570964091629499810490347273598),(127,616746164047231900640146350121240960853407511815682739358756240895210052427008077874751527019831261265075064809126656223191172598578558)])]
def row3:List Group:=[
  (169176969802619378166415724179903045806638158927101289451870479972853028688439213261006553764550296873418139914778855915222490228324734,[(0,169176969802619378166415724179903045806638158927101293246145660101230120328013250025691918300501154397128142359724968686519922269747582),(9,169176969802619378166415724179903045806638158927349951070075373293930719812512623681056781839948970732138371903225435663728756916091262)]),
  (66965274149060022608665486334877458938329271809913603036006565448675994413262116065971592618721410088630035366150470816711594571856254,[(1,157820114686010883927330962320878025732534441895828364365468020474632997067010893246430838493892713307435353011879855829700851816855934),(2,430384636296863467883327390278879726115149952153572636971026845167372730109535114493752482511554050392721298614229672554776327427586430),(10,157820114686010883927330962320878025732534441896077022189397733667333596551510266901795702033340529642445582555380322806909686463199614)]),
  (169176969802707178641893745347248980452605101081050470186433875942718141459200518940714758548009828626390029915163158498236251437398398,[(3,169176969802707178641893745347248980452605101081050473980709056071095233098774555705400123083960686150100032360109271269533683478821246),(11,169176969802707178641893745347248980452605101081299131804638769263795832583273929360764986623408502485110261903609738246742518125164926)]),
  (65556758033478276975877337176467765013989711947318184351534406642947520812954627439447944349963121393258189525904408411177867408177534,[(4,156500324000641004370049322416360910486704848019644971811401317015484191348553184639844469406129757078562623690384558338465651826227582),(5,157831205453818995502646961224749590664354337815825363767483147214179209576299884938903657121059744076049371471646032052943559421983102),(6,429064845611493588326045750374362610869320358277389244416960141708223924391077405887166113423791094163848569292734375063541127436958078),(7,430395727064671579458643389182751291046969848073569636373041971906918942618824106186225301138721081161335317073995848778019035032713598),(12,156500324000641004370049322416360910486704848019893629635331030208184790833052558295209332945577573413572853233885025315674486472571262),(13,157831205453818995502646961224749590664354337816074021591412860406879809060799258594268520660507560411059601015146499030152394068326782)]),
  (169950276924900959991102345687379172319683082991010138775556955682007893214989719077809704968202605144300840583687825712120217611401598,[(8,169950276924900959991102345687379172319683082991010142569832135810384984854563755842495069504153462668010843028633938483417649652824446),(14,169950276924900959991102345687379172319683082991258800393761849003085584339063129497859933043601279003021072572134405460626484299168126)]),
  (313571985989963649340303819534472995698410220178003802440353227728855607715860518178884497682412800595908304605071423276810852850187742,[(15,313571985989963649340303819534472997885660944961015726812855454846476973069029949072096934108183407005861303804447346500324029873241566),(16,313571985989963649340303819534616339361909599647479478746309608162655393027683535749118096984874483275663834905575799436380235705597406)]),
  (446594123294800740325887348167572810254030796201282926726362105372528750859406011856481258093136334911971226805228623959808057835775966,[(17,446594123294800740325887348167572814628532245767306775471366559607771481565744873642906130944677547731877225203980470406834411881883614),(28,446594123294800740325887348167859497581029555140234279338274866240128321483052046996948456698059700271482287406237376278946823546595294)]),
  (447128514593833477537354371289762713133833595131942591031349710730684611321012534607632917589827808048197442486416283396237800311875550,[(18,447128514593833477537354371289762717508335044697966439776354164965927342027351396394057790441369020868103440885168129843264154357983198),(29,447128514593833477537354371290049400460832354070893943643262471598284181944658569748100116194751173407708503087425035715376566022694878)]),
  (446596202843098321076763187097576309983310011469075522929267320669690203153094946074692486306371363517269053045092923636730191190419422,[(19,446596202843098321076763187097576314357811461035099371674271774904932933859433807861117359157912576337175051443844770083756545236527070),(30,446596202843098321076763187097862997310308770408026875541180081537289773776740981215159684911294728876780113646101675955868956901238750)]),
  (46738935404699784407823498010045684774285778681259637124534476789187238776810128379713933532437629615383257598919026142701926623995870,[(20,140521888430498108769132503025387861276552740662112316696641180514112709012198209091444340694445641033579047404180072090994741895227358),(21,163146873134523958023292362767995424296594067197178979950032293891928018883892114175450531848255419990853759685625125237119171023071198),(22,413086410041350692725128930983389561659168250919856589302200005206852442054722430338765984712106978118864993006529888816070217505957854),(23,435711394745376541979288790725997124679209577454923252555591118584667751926416335422772175865916757076139705287974941962194646633801694),(31,137682891278538247541585111464720162695145469441501498126244851249637412227602094121995532653977631531116919865100857065208333160933342),(32,140521888430498108769132503025674544229050050035039820563549487146469548929505382445486666447827793573184109606436977963107153559939038),(33,140522061722353991320061226676561053171781514812357031552085435301443337343337120297088106446228175081907740693387663050830392870823902),(34,410247412889390831497581539422721863077760979699245770731803675942377145270126315369317176671638968616402865467450673790283808771663838),(35,413086410041350692725128930983676244611665560292784093169108311839209281972029603692808310465489130658470055208786794688182629170669534),(36,413086583333206575276057654634562753554397025070101304157644259994183070385861341544409750463889512167193686295737479775905868481554398)]),
  (49581095133029502189819945892953556987179009775098638064451545965853350053423143896662121960000807261486485576776476046958500957906910,[(24,140524661100192229583991931132846706834395595413449270475047730445255659655786526118798155331757798242986915695062359649975207380641758),(25,163149645804218078838151790875454269854436921948515933728438843823070969527480431202804346485567577200261627976507412796099636508485598),(26,413089182711044813539988359090848407217011105671193543080606555137995392698310747366119799349419135328272861297412176375050682991372254),(27,435714167415070662794148218833455970237052432206260206333997668515810702570004652450125990503228914285547573578857229521175112119216094),(37,140524661100192229583991931133133389786892904786376774341956037077612499573093699472840481085139950782591977897319265522087619045353438),(38,413089182711044813539988359091135090169508415044121046947514861770352232615617920720162125102801287867877923499669082247163094656083934)]),
  (585717803282847243226894897822964482057464885464813495294610929934638263165230242681701677709759156772940142246607707799711910285143422,[(39,585717803282847243226894897822964482057464885464813499088886110063015354804804279446387042245710014296650144691553820571009342326566270),(40,585717803282847243226894897822964482057464885465062156912815823255715954289303653101751905785157830631660374235054287548218176972909950)]),
  (65244896867536266779501372510973315254617717490016487392177711055856384122204400895828342776536414446735454789531967728177546730663294,[(41,65244896870180490654662366906780976486748801649330108021172425997183525123089042443116270427812600050349317151395388961926356184591742),(56,65244896870180490654662366906780976486748801649454436933137282593533824865338729270798702197536508217854431923145622450530773507763582),(57,65244896909843848782077282843895894968715064039158717910994155750612752581803076744977382947047860844237349014001095172032175006018942)]),
  (109962513694316768832319411085558314272739635445673624373552796165391976888370512706099820262650707231976978044640293414575034941828478,[(42,110672317138655921311532479512506604932950447496283454045791153879356460944053394412885981361889552567583772556509833962712061780159870),(43,291672194770862715344811357453367109093281059776816760072920060901878939917604635084935510592367784225781470808070259131707494802910590),(58,110672317138655921311532479512506604932950447496407782957756010475706760686303081240568413131613460735088887328260067451316479103331710),(59,110672317178319279438947395449621523414916709886112063935612883632785688402767428714747093881124813361471804419115540172817880601587070)]),
  (65244896923063225005740655733297147808659663763888246711827336979351824063345742122620201522872044363640235257485791391579919849352574,[(44,65244896923063225005740655733297147808659663763888248608964927043540369883132760504962883790847473125495236479958847777228635870063998),(60,65244896923063225005740655733297147808659663764012577520929783639890669625382447332645315560571381293000351251709081265833053193235838)]),
  (109962513762403633362232959817026717102232286500416802871530802016261256789046329799613062414408403872867291818956404144488252871011710,[(45,110672317204098561966285033848167346530312014391713013811912034853087145663631588341453978130346492366715225191435579844525186276126078),(46,291672194836305355999563911789027850690642626672246319839040941875609624637182829013503507360824724024912923442996005013520619298876798),(61,110672317204098561966285033848167346530312014391837342723876891449437445405881275169136409900070400534220339963185813333129603599297918)]),
  (655797039804318031160197341539644583811099874710165580622417947707180460780234591158802687888830712454260628403944776001627330691198334,[(47,655797039804318031160197341539644583811099874710165582519555537771369006600021609541145370156806141216115629626417832387276046711909758),(62,655797039804318031160197341539644583811099874710289911431520394367719306342271296368827801926530049383620744398168065875880464035081598)]),
  (98605658693303508031273591898737846718842514808754278654952608579402252344856954338593528742469293304605624990037472978959378422427006,[(48,102154675901778151051533962054440993859241154265235325768308412506777513438635173518427378250258020726425286962541125936549181365153150),(49,110672317202117294300158850428128546996197888960789834287232125778425630096214055432406179625809937510340472762614557709207789977988478),(50,283154553533984945084812839995301498019571766545768631795437319529299992412186414190476907480736252384622985214101551105544614387903870),(51,291672194834324088333437728368989051156528501241323140314361032800948109069765296104455708856288169168538171014174982878203223000739198),(63,102154675901778151051533962054440993859241154265359654680273269103127813180884860346109810019981928893930401734291359425153598688324990),(64,110672317202117294300158850428128546996197888960914163199196982374775929838463742260088611395533845677845587534364791197812207301160318)]),
  (7750818074381706582001633295881117990881875273293602382869569969706460622962408336414822078683090542516409183525450198618734590422398,[(52,102154675904422374926079300103429991353680377913725206450839644863096678526039309210270405191316482595714942817304050537103352599670142),(53,110672317204761518174704188477117544490637112609279714969763358134744795183618191124249206566868399379630128617377482309761961212505470),(54,283154553536629168959358178044290495514010990194258512477968551885619157499590549882319934421794714253912641068864475706098785622420862),(55,291672194836968312207983066417978048650967724889813020996892265157267274157169431796298735797346631037827826868937907478757394235256190),(65,11299835346317722606125868950968134702426534553425827972761227544758305805333270302616992555413890334053853273148092999215197253528958),(66,19817476646656865854750757324655687839383269248980336491684940816406422462912152216595793930965807117969039073221524771873805866364286),(67,102154675862114792923503389770507411639583031364831635653090503425229455370727025398828910828228281295078279358808446456106274991369598),(68,102154675904422374926079300103429991353680377913849535362804501459446978268288996037952836961040390763220057589054284025707769922841982),(69,110672317162453936172128278144194964776539766060386144172014216696877572028305907312807712203780198078993465158881878228764883604204926),(70,110672317204761518174704188477117544490637112609404043881728214731095094925867877951931638336592307547135243389127715798366378535677310)]),
  (618890638116918430692766473543036080987350390348456198528526215106659730849501082801121886023640710000886619714232367024605864155135454,[(71,618890638116918430692766473543036080987350390348456198587811764796165622906369427125570094844514942149694588502434650036657386530782686),(73,618890638116918430692766473543036080987350390348460083866310666564801569773314729838935170837318814279929123339051844833176274572131806)]),
  (618890640824603678857624734703297271266215471261299301022450412093951767731738709372959653740594289468765890633002349210450672651582942,[(72,618890640824603678857624734703297271266215471261299301081735961783457659788607053697407862561468521617573859421204632222502195027230174),(74,618890640824603678857624734703297271266215471261303186360234863552093606655552356410772938554272393747808394257821827019021083068579294)]),
  (431501937877579276465764206267735531010497031730007982858113295330728957699986324011660931374796491894935850660135950935021289670688222,[(75,431501937877579276465764206267735531010497031730007982887756070175481903728420496173885035785233607969339835054237092441047050858511838),(81,431501937877579276465764206267735531010497031730009925527005521059799877161893147530567573781635544034457102472545689839306494879186398)]),
  (647280698310557725806006606936632432891567205576537052660512822465356404065415146535260668166165297691987773722267049057270029534871006,[(76,647280698310557725806006606936632432891567205576537052690155597310109350093849318697484772576602413766391758116368190563295790722694622),(82,647280698310557725806006606936632432891567205576538995329405048194427323527321970054167310573004349831509025534676787961555234743369182)]),
  (601851157924532820669575412216739977077787729523439426483659601353561286097461316426018512791766745645072284043683010098954717239950814,[(77,601851157924532820669575412216739977077787729523439426513302376198314232125895488588242617202203861719476268437784151604980478427774430),(83,601851157924532820669575412216739977077787729523441369152551827082632205559368139944925155198605797784593535856092749003239922448448990)]),
  (601851157924533008695948860864907521635208434547990953187399519692913385882065866379118461389638776276448042091258286683014551955815902,[(78,601851157924533008695948860864907521635208434547990953217042294537666331910500038541342565800075892350852026485359428189040313143639518),(84,601851157924533008695948860864907521635208434547992895856291745421984305343972689898025103796477828415969293903668025587299757164314078)]),
  (647280654479902801398104256190236701961241886090320443072370958808189915767382290566593095109947886331989246005644420315417392100916702,[(79,647280654479902801398104256190236701961241886090320443102013733652942861795816462728817199520385002406393230399745561821443153288740318),(85,647280654479902801398104256190236701961241886090322385741263184537260835229289114085499737516786938471510497818054159219702597309414878)]),
  (600961853463261367595480093381786271628335186450247492953644544787034144621452993004394456789803360596703051039571997061881620187299294,[(80,600961853463261367595480093381786271628335186450247492983287319631787090649887165166618561200240476671107035433673138567907381375122910),(86,600961853463261367595480093381786271628335186450249435622536770516105064083359816523301099196642412736224302851981735966166825395797470)]),
  (618316175445437445880797683989844042078161469099973018011133152913526135243673279628180571383294066952937423314583916957320204567166430,[(87,618316175445437445880797683989844042078161469099973018070418702603032027300541623952628780204168299101745392102786199969371726942813662),(89,618316175445437445880797683989844042078161469099976903348917604371667974167486926665993856196972171231979926939403394765890614984162782)]),
  (618316178153122694045655945150105232357026550012816120505057349900818172125910906200018339100247646420816694233353899143165013063613918,[(88,618316178153122694045655945150105232357026550012816120564342899590324064182779250524466547921121878569624663021556182155216535439261150),(90,618316178153122694045655945150105232357026550012820005842841801358960011049724553237831623913925750699859197858173376951735423480610270)]),
  (646220108660362244473962625950836021879414664864287605591657948876974203714784376768166327649645264007671396207305870644870177535540702,[(91,646220108660362244473962625950836021879414664864287605621300723721727149743218548930390432060082380082075380601407012150895938723364318),(95,646220108660362244473962625950836021879414664864289548260550174606045123176691200287072970056484316147192648019715609549155382744038878)]),
  (600260337502918899511136280228078866472297493191313302071921638316736395539355312898363738962495763819094238425127424119140740364746206,[(92,600260337502918899511136280228078866472297493191313302101564413161489341567789485060587843372932879893498222819228565625166501552569822),(96,600260337502918899511136280228078866472297493191315244740813864045807315001262136417270381369334815958615490237537163023425945573244382)]),
  (600260337569023850814762384192755152228272777024720034356806812184653283056285156910025889019220338871196177277149158341047757611449822,[(93,600260337569023850814762384192755152228272777024720034386449587029406229084719329072249993429657454945600161671250299847073518799273438),(97,600260337569023850814762384192755152228272777024721977025699037913724202518191980428932531426059391010717429089558897245332962819947998)]),
  (611658923922773992609436976405357555111879299094822250706294477410027976900271521671652246144383267234051248934588865335857898067574238,[(94,611658923922773992609436976405357555111879299094822250735937252254780922928705693833876350554820383308455233328690006841883659255397854),(98,611658923922773992609436976405357555111879299094824193375186703139098896362178345190558888551222319373572500746998604240143103276072414)])]
end Roots87
end

-- phase87/Atlas87.lean
section
namespace Atlas87
open Core75 Groups86 Views87 Masks86 Roots87
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000
def rows (third:Bool):=if third then row3 else row1
def ids (third:Bool):=(rows third).flatMap fun g=>g.2.map Prod.fst
theorem cover₁:(ids false).Perm (List.range 128):=by decide +kernel
theorem cover₃:(ids true).Perm (List.range 99):=by decide +kernel
def valid (g:Group):=g.2.all (fun m=>(m.2 &&& g.1)==g.1)
theorem checked:∀b:Bool,(rows b).all valid=true:=by decide +kernel
theorem inclusion (b:Bool)(g:Group)(h:g∈rows b)(m:Nat×Nat)(u:m∈g.2):sub false m.2 g.1:=by
  have a:=List.all_eq_true.mp (checked b) g h
  have q:=eq_of_beq (List.all_eq_true.mp a m u)
  intro d y v
  have z:=congrArg (fun x:Nat=>x.testBit (64*d.val+y.val)) q
  simpa only [number,Bool.false_eq_true,↓reduceIte,Nat.testBit_and,v,Bool.and_true]using z
def read (turn:Bool)(G:Graph)(base:Nat):=view turn (withFar G base)
theorem bothWays (b:Bool)(g:Group)(h:g∈rows b)(m:Nat×Nat)(u:m∈g.2)
  (G:Graph)(q:codes G m.2)(n:matched b G)(f:free G)(turn:Bool):
  matched b (read turn G g.1) ∧ free (read turn G g.1):=by
  obtain ⟨a,c⟩:=Views87.project b false G _ _ n f q (inclusion b g h m u)
  exact both b turn _ a c
def atlas (b:Bool)(G:Graph):=∃H,Nonempty (Facet86.Move G H) ∧ matched b H ∧
   ∃g∈rows b,∃m∈g.2,codes H m.2
def tests (b:Bool):=∀g∈rows b,∀m∈g.2,∀G:Graph,matched b G→codes G m.2→
    (∀t,matched b (read t G g.1) ∧ free (read t G g.1))→¬free G
theorem forbidden (b:Bool)(G:Graph)(f:free G)(cover:matched b G→atlas b G)
  (verified:tests b):¬matched b G:=by
  intro a
  obtain ⟨H,⟨w⟩,n,g,h,m,u,q⟩:=cover a
  have c:=Facet86.moveFree G H w f
  exact verified g h m u H n q (bothWays b g h m u H q n c) c
end Atlas87
end

-- phase87/Pair87.lean
section
namespace Pair87
open Core75 Facet86 Views87
def counts (a b c:Nat)(i:Fin 7):Nat:=
  ([38,40,40,a,b,c,51]:List Nat)[i.val]!
theorem partition (a b c:Nat)(p:40≤a)(q:a≤b)(r:b≤c)(u:c≤44)(h:a+b+c=128):
 (a=40 ∧ b=44 ∧ c=44) ∨ (a=41 ∧ b=43 ∧ c=44) ∨
 (a=42 ∧ b=42 ∧ c=44) ∨ (a=42 ∧ b=43 ∧ c=43):=by omega
theorem survivor (G:Graph)(f:free G)(v:joins G=85)(a b c:Nat)
  (n:size G=counts a b c)(p:40≤a)(q:a≤b)(r:b≤c)(u:c≤44)(h:a+b+c=128)
  (zero:size G≠counts 40 44 44)
  (cover:∀t,matched t G→Atlas87.atlas t G)
  (verified:∀t,Atlas87.tests t):a=42 ∧ b=42 ∧ c=44:=by
  obtain z|z|z|z:=partition a b c p q r u h
  · rw [z.1,z.2.1,z.2.2]at n
    exact False.elim (zero n)
  · rw [z.1,z.2.1,z.2.2]at n
    exact False.elim (Atlas87.forbidden false G f (cover false) (verified false) ⟨n,v⟩)
  · exact z
  rw [z.1,z.2.1,z.2.2]at n
  exact False.elim (Atlas87.forbidden true G f (cover true) (verified true) ⟨n,v⟩)
end Pair87
end

-- phase88/Split88.lean
section
namespace Split88
open Core75 Facet86 Atlas88
set_option maxHeartbeats 1000000
theorem triple (b c d:Nat)(p:41≤b)(q:b≤c)(r:c≤d)(s:d≤44)(u:b+c+d=127):
 (b=41 ∧ c=42 ∧ d=44)∨(b=41 ∧ c=43 ∧ d=43)∨(b=42 ∧ c=42 ∧ d=43):=by omega
theorem two (G:Graph)(f:free G)(v:joins G=85)(a b c d:Nat)
 (n:size G=counts a b c d)(w:40≤a)(p:a≤b)(q:b≤c)(r:c≤d)(s:d≤44)(u:a+b+c+d=168)
 (old:a=40→b=42 ∧ c=42 ∧ d=44)
 (fifth:size G≠counts 41 41 43 43)
 (cover:∀t,profile t G→atlas t G)(test:∀t,tests t):
 (a=40 ∧ b=42 ∧ c=42 ∧ d=44)∨(a=42 ∧ b=42 ∧ c=42 ∧ d=42):=by
  by_cases z:a=40
  · exact Or.inl ⟨z,old z⟩
  by_cases y:a=41
  · rcases triple b c d (by omega) q r s (by omega) with ⟨i,j,k⟩|⟨i,j,k⟩|⟨i,j,k⟩
    · rw [y,i,j,k]at n
      exact False.elim (Atlas88.forbidden false G f (cover false) (test false) ⟨n,v⟩)
    · rw [y,i,j,k]at n
      exact False.elim (fifth n)
    rw [y,i,j,k]at n
    exact False.elim (Atlas88.forbidden true G f (cover true) (test true) ⟨n,v⟩)
  omega
end Split88
end

-- phase75/Fold75.lean
section
namespace Fold75
open Core75
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
abbrev Lab := Nat→Axis→Bool
def fold (E : Lab) (k : Axis) : Lab := fun x i =>
  if i=k then E x i else if E x k=E (step x i) k then !(E x i) else E x i
def steady (E : Lab) := ∀ x i,E (step x i) i=E x i

theorem stay (E : Lab) (ok : steady E) (k : Axis) : steady (fold E k):=by
  intro x i
  simp [fold,twice,ok x i,eq_comm]

abbrev Shape:=Bool×Bool×Bool×Bool
def shape (E : Lab) (a b : Axis) (x : Nat) : Shape :=
  (E x a,E (step x b) a,E x b,E (step x a) b)
def even (q : Shape) := !(q.1 ^^ q.2.1 ^^ q.2.2.1 ^^ q.2.2.2)
def up (q : Shape):= (q.1==q.2.1 && q.2.1==q.2.2.1 && q.2.2.1==q.2.2.2).toNat
def dn (q : Shape):= (q.1==q.2.1 && q.2.1!=q.2.2.1 && q.2.2.1==q.2.2.2).toNat
def solid (q : Shape):= (q.1 && q.2.1 && q.2.2.1 && q.2.2.2).toNat
def twin (q : Shape):= (q.1 && q.2.1 && !q.2.2.1 && !q.2.2.2).toNat
def corners (f : Bool→Bool→Nat) (q : Shape):=
  f q.1 q.2.2.1 + f q.1 q.2.2.2 + f q.2.1 q.2.2.1 + f q.2.1 q.2.2.2
def equal (a b : Bool):=(a==b).toNat
def second (_ b : Bool):=b.toNat
def eqs (E : Lab) (a b : Axis):=total V fun x=>equal (E x a) (E x b)
def dir (E : Lab) (a : Axis):=total V fun x=>(E x a).toNat
def census (E : Lab) (a b : Axis) (f : Shape→Nat):=total V fun x=>f (shape E a b x)

theorem around (E : Lab) (s : steady E) (a b : Axis) (f : Bool→Bool→Nat) :
    census E a b (corners f)=4*total V (fun x=>f (E x a) (E x b)):=by
  let F:=fun x=>f (E x a) (E x b)
  have p (x : Nat) : corners f (shape E a b x)=
      F x+F (step x a)+F (step x b)+F (step (step x a) b):=by
    have t:E (step (step x a) b) a=E (step x b) a:=by rw [commute,s]
    simp only [corners,shape,F,t,s (step x a) b,s x a,s x b]
  unfold census
  simp only [p,add]
  rw [repeatSum (fun y=>F (step y b)) a,repeatSum F a,repeatSum F b]
  change _=4*total V F
  omega

theorem score (E : Lab) (s : steady E) (a b : Axis) :
    2*eqs E a b+census E a b dn=256+census E a b up:=by
  have val : ∀ x y u v : Bool, let z:=(x,y,u,v)
    corners equal z+2*dn z=2+2*up z:=by decide +kernel
  have h:=totalCong V _ _ (fun x _=>val (E x a) (E (step x b) a) (E x b) (E (step x a) b))
  change total V (fun x=>corners equal (shape E a b x)+2*dn (shape E a b x))=
    total V (fun x=>2+2*up (shape E a b x)) at h
  simp only [add,scale,const] at h
  change census E a b (corners equal)+2*census E a b dn=512+2*census E a b up at h
  have z:=around E s a b equal
  change _=4*eqs E a b at z
  omega

def invert (q : Shape):Shape:=if q.1=q.2.1 then
    (q.1,q.2.1,!q.2.2.1,!q.2.2.2) else q

theorem inverted (E : Lab) (s : steady E) (a b : Axis) (ne : b≠a) (x : Nat):
    shape (fold E a) a b x=invert (shape E a b x):=by
  have t:E (step (step x a) b) a=E (step x b) a:=by rw [commute,s]
  by_cases c:E x a=E (step x b) a <;> simp [shape,invert,fold,ne,s x a,t,c]

theorem normal (E : Lab) (s : steady E) (a b : Axis) (ne : b≠a) :
    14*eqs E a b+2*eqs (fold E a) a b+6*dir E b+12*census E a b twin=
    2048+6*dir (fold E a) b+12*census E a b solid:=by
  let D:=fold E a
  have val : ∀ x y u v : Bool, let z:=(x,y,u,v);let r:=invert z
    14*corners equal z+2*corners equal r+6*corners second z+48*twin z=
    32+6*corners second r+48*solid z:=by decide +kernel
  have t (x:Nat): 14*corners equal (shape E a b x)+2*corners equal (shape D a b x)+
      6*corners second (shape E a b x)+48*twin (shape E a b x)=
      32+6*corners second (shape D a b x)+48*solid (shape E a b x):=by
    unfold D
    rw [inverted E s a b ne]
    exact val _ _ _ _
  have h:=totalCong V _ _ (fun x _=>t x)
  simp only [add,scale,const] at h
  change 14*census E a b (corners equal)+2*census D a b (corners equal)+
      6*census E a b (corners second)+48*census E a b twin=
      8192+6*census D a b (corners second)+48*census E a b solid at h
  have f:steady D:=stay E s a
  rw [around E s,around D f,around E s,around D f] at h
  change 14*(4*eqs E a b)+2*(4*eqs D a b)+6*(4*dir E b)+48*census E a b twin=
      8192+6*(4*dir D b)+48*census E a b solid at h
  unfold D at h
  omega
end Fold75
end

-- phase75/Degree75.lean
section
namespace Degree75
open Core75 Fold75
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200

def box (f : Axis→Axis→Nat):=total axes fun a=>total axes (f a)
def atV (E : Lab) (x : Nat):=total axes fun i=>(E x i).toNat
def charge (d : Nat):=(d-5)*(d-6)/2+(5-d)*(6-d)/2
def Q (E : Lab):=total V fun x=>charge (atV E x)
def totD (E : Lab):=total axes (dir E)
def gross (E : Lab):=box (eqs E)
theorem axLen : axes.length=8:=rfl
theorem vLen : V.length=256:=rfl

theorem splitCount (f : Axis→Bool) :
    total axes (fun i=>(f i).toNat)+total axes (fun i=>(!(f i)).toNat)=8:=by
  rw [←add]
  have e: (fun i=>(f i).toNat+(!(f i)).toNat)=(fun _=>1):=by
    funext i;cases f i <;> rfl
  rw [e,const,axLen]

theorem vertex (E : Lab) (x : Nat) :
    box (fun a b=>equal (E x a) (E x b))=6*atV E x+4+4*charge (atV E x):=by
  let p:=atV E x
  let n:=total axes fun i=>(!(E x i)).toNat
  have h:p+n=8:=splitCount (E x)
  have part (a : Axis) : total axes (fun b=>equal (E x a) (E x b))=
      p*(E x a).toNat+n*(!(E x a)).toNat:=by
    cases e:E x a
    · simp [n,equal]
    · simp [p,atV,equal]
  unfold box
  simp only [part,add,scale]
  change p*p+n*n=6*p+4+4*charge p
  have aux : ∀ z : Fin 9,z.val*z.val+(8-z.val)*(8-z.val)=6*z.val+4+4*charge z.val:=by
    decide +kernel
  have q:=aux ⟨p,by omega⟩
  rw [show n=8-p by omega]
  exact q

theorem swapBox (f : Nat→Axis→Axis→Nat):
    box (fun a b=>total V fun x=>f x a b)=total V (fun x=>box (f x)):=by
  unfold box
  have u (a:Axis): total axes (fun b=>total V fun x=>f x a b)=
      total V fun x=>total axes (f x a):=swapTotals _ _ _
  simp only [u]
  rw [swapTotals]
theorem countV (E : Lab) : totD E=total V (atV E):=by
  unfold totD atV dir
  rw [swapTotals]
theorem countG (g : Graph) : totD (on g)=2*edgeCount g:=(countV _).trans (handshake g)

theorem measured (E : Lab) : gross E=6*totD E+1024+4*Q E:=by
  unfold gross eqs
  rw [swapBox (fun x a b=>equal (E x a) (E x b))]
  simp only [vertex,add,scale,const,vLen,countV,Q]
end Degree75
end

-- phase75/Balance75.lean
section
namespace Balance75
open Core75 Fold75 Degree75
set_option maxHeartbeats 3500000
set_option maxRecDepth 8100

abbrev Tile:=Axis→Axis→Nat
def hor (k : Axis) (f : Tile) : Tile:= fun a b =>
  if a=k ∨ b=k ∨ a=b then 0 else f a b
def ver (k : Axis) (f : Axis→Nat) : Tile:=fun a b=>
  (if a=k then (if b=k then 0 else f b) else 0)+
  (if b=k then (if a=k then 0 else f a) else 0)
def horFaces (E : Lab) (k : Axis) (f : Shape→Nat):=
  box (hor k (fun a b=>census E a b f))
def verFaces (E : Lab) (k : Axis) (f : Shape→Nat):=
  box (ver k (fun b=>census E k b f))

theorem plus (f g : Tile) : box (fun a b=>f a b+g a b)=box f+box g:=by
  simp only [box,add]
theorem times (j : Nat) (f : Tile) : box (fun a b=>j*f a b)=j*box f:=by
  simp only [box,scale]
theorem sym (E : Lab) (a b : Axis): eqs E a b=eqs E b a:=by
  unfold eqs
  apply totalCong;intro x _
  cases E x a <;> cases E x b <;> rfl
theorem diag (E : Lab) (a : Axis):eqs E a a=256:=by simp [eqs,equal,const,vLen]

theorem verCount (f : Axis→Nat) (k : Axis):
    box (ver k f)+2*f k=2*total axes f:=by
  have h:∀ k:Axis,k∈axes:=by decide +kernel
  have n:axes.Nodup:=by decide +kernel
  let q:=fun i=>if i=k then 0 else f i
  have p:total axes q+f k=total axes f:=by
    have v:=pick axes n k f
    rw [if_pos (h k)] at v
    rw [←v,←add]
    apply totalCong;intro x _;by_cases b:x=k <;>simp [q,b]
  have v (a:Axis):total axes (fun b=> if b=k then q a else 0)=q a:=by
    rw [pick axes n k,if_pos (h k)]
  unfold ver box
  change total axes (fun a=>total axes fun b=>(if a=k then q b else 0)+(if b=k then q a else 0))+2*f k=_
  simp only [add]
  rw [swapTotals axes axes (fun a b=>if a=k then q b else 0)]
  simp only [v]
  change total axes q+total axes q+2*f k=_
  omega

def base (a b : Axis):=if a=b then 4096 else 2048
def hf (E : Lab) (k : Axis) (u : Shape→Nat):=hor k (fun a b=>census E a b u)
def vf (E : Lab) (k : Axis) (u : Shape→Nat):=ver k (fun b=>census E k b u)

theorem tile (E : Lab) (s : steady E) (k a b : Axis):
    let D:=fold E k
    14*eqs E a b+2*eqs D a b+7*hf E k dn a b+hf D k dn a b+12*vf E k twin a b+6*ver k (dir E) a b=
    base a b+7*hf E k up a b+hf D k up a b+12*vf E k solid a b+6*ver k (dir D) a b:=by
  dsimp only
  by_cases ab:a=b
  · subst b
    by_cases e:a=k <;>simp [diag,hf,vf,hor,ver,base,e]
  by_cases ak:a=k
  · subst a
    have t:=normal E s k b (Ne.symm ab)
    simp [hf,vf,ver,hor,base,ab,Ne.symm ab]
    omega
  by_cases bk:b=k
  · subst b
    have t:=normal E s k a ak
    rw [sym E a k,sym (fold E k) a k]
    simp [hf,vf,ver,hor,base,ak]
    omega
  have t:=score E s a b
  have z:=score (fold E k) (stay E s k) a b
  simp [hf,vf,hor,ver,base,ak,bk,ab]
  omega

theorem raw (E : Lab) (s : steady E) (k : Axis):
    let D:=fold E k
    96*totD E+56*Q E+8*Q D+7*horFaces E k dn+horFaces D k dn+12*verFaces E k twin=
    131072+7*horFaces E k up+horFaces D k up+12*verFaces E k solid:=by
  let D:=fold E k
  have cong (f g : Tile) (ok:∀ a b,f a b=g a b):box f=box g:=
    congrArg box (funext fun a=>funext (ok a))
  have e:=cong _ _ (tile E s k)
  simp only [plus,times] at e
  change 14*gross E+2*gross D+7*horFaces E k dn+horFaces D k dn+
     12*verFaces E k twin+6*box (ver k (dir E))=
     box base+7*horFaces E k up+horFaces D k up+12*verFaces E k solid+6*box (ver k (dir D)) at e
  have b:box base=147456:=by decide +kernel
  have v:=verCount (dir E) k
  have u:=verCount (dir D) k
  have x:dir E k=dir D k:=by simp [D,dir,fold]
  rw [measured,measured,b] at e
  change _+_=2*totD E at v
  change _+_=2*totD D at u
  dsimp only
  unfold D at *
  omega

theorem identity (g : Graph) (k : Axis) :
    let E:=on g
    let D:=fold E k
    192*edgeCount g+56*Q E+8*Q D+7*horFaces E k dn+horFaces D k dn+12*verFaces E k twin=
    131072+7*horFaces E k up+horFaces D k up+12*verFaces E k solid:=by
  have h:=raw (on g) (same g) k
  dsimp only at *
  rw [countG] at h
  omega
end Balance75
end

-- phase75/Bound75.lean
section
namespace Bound75
open Core75 Fold75 Degree75 Balance75
set_option maxHeartbeats 3000000
set_option maxRecDepth 7200

def blank (q : Shape):= (!q.1 && !q.2.1 && !q.2.2.1 && !q.2.2.2).toNat
def adjacent (q : Shape):= (q.1!=q.2.1 && q.2.2.1!=q.2.2.2).toNat
def changeSign (v a b : Bool):=if a=b then !v else v
def square (r t : Shape) : Shape :=
  (changeSign r.1 t.1 t.2.1,changeSign r.2.1 t.2.2.1 t.2.2.2,
   changeSign r.2.2.1 t.1 t.2.2.1,changeSign r.2.2.2 t.2.1 t.2.2.2)

theorem parity (E : Lab) (k a b : Axis) (ak:a≠k) (bk:b≠k) (x:Nat):
    even (shape (fold E k) a b x)=even (shape E a b x):=by
  have u : ∀ i j l m n p q r : Bool,
      even (square (i,j,l,m) (n,p,q,r))=even (i,j,l,m):=by decide +kernel
  have z:shape (fold E k) a b x=square (shape E a b x)
      (E x k,E (step x a) k,E (step x b) k,E (step (step x a) b) k):=by
    simp only [shape,square,changeSign,fold,if_neg ak,if_neg bk,commute x b a]
  rw [z]
  exact u _ _ _ _ _ _ _ _

theorem noSolid (g : Graph) (ok : free g) (a b : Axis) (ne:a≠b) (x:Nat) (v:x∈V) :
    solid (shape (on g) a b x)=0:=by
  have q:=ok x (List.mem_range.mp v) a b ne
  unfold solid shape
  cases a₀:on g x a <;> cases a₁:on g (step x b) a <;>
   cases b₀:on g x b <;> cases b₁:on g (step x a) b <;>simp_all

theorem noVer (g : Graph) (ok : free g) (k : Axis) :
    verFaces (on g) k solid=0:=by
  have z (b : Axis) (m:k≠b): census (on g) k b solid=0:=by
    unfold census
    rw [totalCong _ _ (fun _=>0) (noSolid g ok k b m),const]
    simp
  have v:ver k (fun b=>census (on g) k b solid)=(fun _ _=>0):=by
    funext a b
    by_cases x:a=k <;>by_cases y:b=k <;> simp [ver,x,y,z,Ne.symm]
  simp [verFaces,v,box,const]

theorem monoBox (f l : Tile) (u:∀ a b, f a b≤l a b) : box f≤box l :=by
  apply totalLe;intro a _
  apply totalLe;intro b _
  exact u a b

theorem upper (g : Graph) (ok : free g) (k : Axis) :
    let E:=on g
    7*horFaces E k up+horFaces (fold E k) k up ≤
      8*horFaces E k blank+horFaces E k adjacent+horFaces E k dn:=by
  let E:=on g
  have val : ∀ a b c d : Bool, let r:=(a,b,c,d)
    solid r=0 → 7*up r+(even r).toNat=8*blank r+adjacent r+dn r:=by decide +kernel
  have u : ∀ a b c d : Bool, up (a,b,c,d)≤(even (a,b,c,d)).toNat:=by decide +kernel
  have w (a b:Axis):
      7*hf E k up a b+hf (fold E k) k up a b ≤
        8*hf E k blank a b+hf E k adjacent a b+hf E k dn a b:=by
    by_cases skip:a=k∨b=k∨a=b
    · simp [hf,hor,skip]
    have ak:a≠k:=fun x=>skip (.inl x)
    have bk:b≠k:=fun x=>skip (.inr (.inl x))
    have ne:a≠b:=fun x=>skip (.inr (.inr x))
    simp only [hf,hor,if_neg skip,census,←scale,←add]
    apply totalLe;intro x hx
    let r:=shape E a b x
    let t:=shape (fold E k) a b x
    have h:7*up r+(even r).toNat=8*blank r+adjacent r+dn r:=
       val _ _ _ _ (noSolid g ok a b ne x hx)
    have bnd:up t≤(even t).toNat:=u _ _ _ _
    have eq:even t=even r:=parity E k a b ak bk x
    rw [eq] at bnd
    change 7*up r+up t ≤ 8*blank r+adjacent r+dn r
    omega
  have v:=monoBox _ _ w
  simp only [plus,times] at v
  exact v

theorem bound (g : Graph) (ok : free g) (k : Axis) :
    let E:=on g
    192*edgeCount g+56*Q E+8*Q (fold E k)+6*horFaces E k dn+
        horFaces (fold E k) k dn+12*verFaces E k twin ≤
      131072+8*horFaces E k blank+horFaces E k adjacent:=by
  have a:=identity g k
  have b:=upper g ok k
  have c:=noVer g ok k
  dsimp only at *
  omega

def oddShores (g : Graph) (k : Axis) :=
  ∀ x<256,∀ a b : Axis,a≠b → a≠k → b≠k → even (shape (on g) a b x)=false

theorem clean (g:Graph) (k:Axis) (odd:oddShores g k) (f:Shape→Nat)
    (cancel:∀ q,even q=false → f q=0) : horFaces (on g) k f=0:=by
  have v:hor k (fun a b=>census (on g) a b f)=(fun _ _=>0):=by
    funext a b
    by_cases skip:a=k∨b=k∨a=b
    · simp [hor,skip]
    have ak:a≠k:=fun x=>skip (.inl x)
    have bk:b≠k:=fun x=>skip (.inr (.inl x))
    have ne:a≠b:=fun x=>skip (.inr (.inr x))
    simp only [hor,if_neg skip,census]
    have p:=totalCong V _ (fun _=>0) (fun x hx=>cancel _ (odd x (List.mem_range.mp hx) a b ne ak bk))
    simpa only [const,Nat.mul_zero] using p
  simp [horFaces,v,box,const]

theorem twoOdd (g : Graph) (ok : free g) (k : Axis) (odd : oddShores g k) :
    edgeCount g≤682:=by
  have t: ∀ a b c d : Bool, even (a,b,c,d)=false →
      blank (a,b,c,d)=0 ∧ adjacent (a,b,c,d)=0:=by decide +kernel
  have z:=clean g k odd blank (fun q h=>(t _ _ _ _ h).1)
  have y:=clean g k odd adjacent (fun q h=>(t _ _ _ _ h).2)
  have h:=bound g ok k
  dsimp only at h
  omega

end Bound75
end

-- phase75/Gauge75.lean
section
namespace Gauge75
open Core75 Fold75 Bound75
set_option maxRecDepth 8000
set_option maxHeartbeats 3800000

def shade (x : Nat) : Nat→Bool
  | 0=>false
  | y+1=>shade x y ^^ x.testBit y

theorem shift (x : Nat) (a : Axis) (t : Nat) :
    shade (step x a) t = (shade x t ^^ decide (a.val<t)):=by
  induction t with
  | zero=>simp [shade]
  | succ t ih=>
    rw [shade,ih,shade]
    simp only [step,Nat.testBit_xor,Nat.testBit_two_pow]
    by_cases y:a.val<t
    · have p:a.val≠t:=by omega
      have q:a.val<t+1:=by omega
      simp [y,p,q]
    · by_cases p:a.val=t
      · subst t;simp
      · have q:¬a.val<t+1:=by omega
        simp [y,p,q]

def labels (b : Nat→Bool) (x : Nat) (i : Axis):=
  shade x i.val ^^ b x ^^ b (step x i)

theorem proper (b : Nat→Bool):steady (labels b):=by
  intro x i
  simp only [labels,twice,shift]
  cases b x <;>cases b (step x i) <;>simp

def build (b : Nat→Bool) : Graph:=fun n=>labels b (n/8) ⟨n%8,by omega⟩
theorem encode (b : Nat→Bool) (x : Nat) (i:Axis) :
    on (build b) x i=labels b x i:=by
  have hi:=i.isLt
  have t:addr x i / 8=min x (step x i):=by unfold addr;omega
  have v:(⟨addr x i %8,by omega⟩:Axis)=i:=by apply Fin.ext;unfold addr;dsimp;omega
  unfold on build
  rw [t,v]
  by_cases p:x≤step x i
  · rw [Nat.min_eq_left p]
  · rw [Nat.min_eq_right (by omega)];exact proper b _ _

theorem odd (b : Nat→Bool) (x:Nat) (a c:Axis) (ac:a≠c) :
    even (shape (on (build b)) a c x)=false:=by
  have z:∀ i j p q r s f : Bool,even
      (i ^^ p ^^ q,i ^^ f ^^ r ^^ s,j ^^ p ^^ r,j ^^ (!f) ^^ q ^^ s)=false:=by
    decide +kernel
  have w:decide (a.val<c.val)= !(decide (c.val<a.val)):=by
    have n:a.val≠c.val:=fun t=>ac (Fin.ext t)
    by_cases t:a.val<c.val
    · have h:¬c.val<a.val:=by omega
      simp [t,h]
    · have h:c.val<a.val:=by omega
      simp [t,h]
  simp only [shape,encode,labels,shift,commute x c a,w]
  exact z _ _ _ _ _ _ _

theorem good (b : Nat→Bool) : free (build b) ∧ ∀ k,oddShores (build b) k:=by
  refine ⟨?_,fun _ x _ a c ac _ _=>odd b x a c ac⟩
  intro x _ a c ac v
  have h:=odd b x a c ac
  simp [even,shape,v.1,v.2.1,v.2.2.1,v.2.2.2] at h
end Gauge75
end

-- phase75/Witness75.lean
section
namespace Witness75
open Core75 Fold75 Bound75 Gauge75
set_option maxRecDepth 36000
set_option maxHeartbeats 0

/-- Gauge extracted from the original edge list by witness75.py. -/
def word : Nat := 0xb03b3e56c1a95e45e61a5454abc4c4ad99b6a15ea1c0b69b2be3a9ca4a565eb6
def graph := build word.testBit

theorem size : edgeCount graph=682:=by
  unfold edgeCount graph
  simp only [encode]
  decide +kernel

theorem sharp (k : Axis) :
    (∀ g,free g→oddShores g k→edgeCount g≤682) ∧
    ∃ g,free g ∧ oddShores g k ∧ edgeCount g=682:=by
  obtain ⟨ok,odd⟩:=good word.testBit
  exact ⟨fun g f h=>twoOdd g f k h,graph,ok,odd k,size⟩
end Witness75
end

-- phase75/Repair75.lean
section
namespace Repair75
open Core75 Fold75 Degree75 Balance75 Bound75
set_option maxHeartbeats 3000000
set_option maxRecDepth 7600

def extras (g r:Graph):Graph:=fun i=>r i && !g i
def delta (g r:Graph):=edgeCount (extras g r)
def agrees (g r:Graph) (k:Axis):=∀ x∈V,on r x k=on g x k

theorem difference (g r:Graph):
    edgeCount r+delta r g=edgeCount g+delta g r:=by
  unfold delta edgeCount
  rw [←add,←add]
  apply totalCong;intro a _
  rw [←add,←add]
  apply totalCong;intro x _
  unfold on extras
  cases g (addr x a) <;>cases r (addr x a) <;> rfl

theorem chargeFull (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k):
    verFaces (on r) k solid≤8*delta g r:=by
  let e:=on (extras g r)
  have point (a:Axis) (ne:k≠a) (x:Nat) (hx:x∈V):
      solid (shape (on r) k a x)≤(e x a).toNat+(e (step x k) a).toNat:=by
    have clean:=noSolid g sq k a ne x hx
    have go:∀ p q u v z w : Bool, solid (p,q,u,v)=0 →
        solid (p,q,z,w)≤(z && !u).toNat+(w && !v).toNat:=by decide +kernel
    unfold shape
    rw [keep x hx,keep _ (small x a hx)]
    exact go _ _ _ _ _ _ clean
  have bound (a:Axis) (ne:k≠a):census (on r) k a solid≤2*dir e a:=by
    have u:=totalLe V _ _ (point a ne)
    rw [add,repeatSum (fun x=>(e x a).toNat) k] at u
    change census (on r) k a solid≤dir e a+dir e a at u
    omega
  have v (a b : Axis):vf (on r) k solid a b ≤ 2*ver k (dir e) a b:=by
    by_cases x:a=k <;>by_cases y:b=k <;>simp [vf,ver,x,y,bound,Ne.symm]
  have z:=monoBox _ _ v
  rw [times] at z
  change verFaces (on r) k solid≤2*box (ver k (dir e)) at z
  have n:=verCount (dir e) k
  change _+_=2*totD e at n
  have d:totD e=2*delta g r:=countG _
  omega

theorem oddFold (r : Graph) (k : Axis) (ok : oddShores r k) :
    horFaces (on r) k up=0 ∧ horFaces (fold (on r) k) k up=0:=by
  have t:∀ a b c d : Bool, even (a,b,c,d)=false → up (a,b,c,d)=0:=by decide +kernel
  refine ⟨clean r k ok up (fun q h=>t _ _ _ _ h),?_⟩
  have v:hor k (fun a b=>census (fold (on r) k) a b up)=(fun _ _=>0):=by
    funext a b
    by_cases skip:a=k∨b=k∨a=b
    · simp [hor,skip]
    have ak:a≠k:=fun x=>skip (.inl x)
    have bk:b≠k:=fun x=>skip (.inr (.inl x))
    have ne:a≠b:=fun x=>skip (.inr (.inr x))
    simp only [hor,if_neg skip,census]
    have point (x : Nat) (h:x∈V) : up (shape (fold (on r) k) a b x)=0:=by
      apply t
      exact (parity _ k a b ak bk x).trans (ok x (List.mem_range.mp h) a b ne ak bk)
    rw [totalCong _ _ (fun _=>0) point,const];simp
  simp [horFaces,v,box,const]

theorem cost (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k) (odd:oddShores r k):
    192*edgeCount g+96*delta g r+56*Q (on r)+8*Q (fold (on r) k)+
      12*verFaces (on r) k twin ≤131072+192*delta r g:=by
  have e:=identity r k
  have z:=chargeFull g r sq k keep
  have h:=oddFold r k odd
  have l:=difference g r
  dsimp only at e
  omega

def extendable (g : Graph) (k : Axis):= ∃ r,agrees g r k ∧ oddShores r k ∧ delta r g=0

theorem sparseRepair (g r:Graph) (sq:free g) (big:683≤edgeCount g)
    (k:Axis) (keep:agrees g r k) (odd:oddShores r k) :
    delta g r < 2*delta r g:=by
  have h:=cost g r sq k keep odd
  omega

theorem sharp (k : Axis) :
    (∀ g,free g → extendable g k → edgeCount g≤682) ∧
      ∃ g,free g ∧ extendable g k ∧ edgeCount g=682:=by
  constructor
  · rintro g sq ⟨r,p,q,z⟩
    have h:=cost g r sq k p q
    omega
  · obtain ⟨g,ok,odd,wt⟩:=(Witness75.sharp k).2
    refine ⟨g,ok,⟨g,fun _ _=>rfl,odd,?_⟩,wt⟩
    simp [delta,edgeCount,on,extras,const]
end Repair75
end

-- phase75/Sites75.lean
section
namespace Sites75
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75
set_option maxHeartbeats 3000000
set_option maxRecDepth 8500

theorem pair (l : List α) [DecidableEq α] (nd:l.Nodup) (x y:α)
    (hx:x∈l) (hy:y∈l) (ne:x≠y) (f:α→Nat): f x+f y≤total l f:=by
  have z:=totalLe l (fun t=>(if t=x then f t else 0)+(if t=y then f t else 0)) f
    (by intro w _;by_cases e:w=x <;>by_cases t:w=y <;>simp_all)
  simpa only [add,pick l nd,if_pos hx,if_pos hy] using z

theorem one (l : List α) [DecidableEq α] (nd:l.Nodup) (x:α)
    (hx:x∈l) (f:α→Nat): f x≤total l f:=by
  have z:=totalLe l (fun t=>if t=x then f t else 0) f
    (by intro w _; by_cases h:w=x <;> simp [h])
  simpa only [pick l nd,if_pos hx] using z

theorem member : ∀ a:Axis,a∈axes :=by decide +kernel
theorem nodup : axes.Nodup :=by decide +kernel

theorem inject (x:Nat) (i j:Axis) (e:step x i=step x j):i=j:=by
  have p:=congrArg (fun t=>x ^^^ t) e
  simp [step,←Nat.xor_assoc] at p
  have q:∀ i j:Axis,2^i.val=2^j.val→i=j:=by decide +kernel
  exact q i j p
theorem stepNe (x:Nat) (i:Axis):x≠step x i:=by
  intro h
  have q:=congrArg (fun t=>t.testBit i.val) h
  cases e:x.testBit i.val <;>simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e] at q

theorem gather (f:Nat→Nat) (x:Nat) (hx:x∈V):
    total axes (fun j=>f (step x j))≤total V f:=by
  let M:=fun (j:Axis) y=>if y=step x j then f y else 0
  have p (j:Axis):total V (M j)=f (step x j):=by
    unfold M;rw [pick V List.nodup_range,if_pos (small x j hx)]
  rw [←totalCong axes _ _ (fun j _=>p j),swapTotals]
  apply totalLe;intro y _
  by_cases hit:∃j,y=step x j
  · obtain ⟨i,e⟩:=hit
    have q(j:Axis):(y=step x j)=(j=i):=by
      apply propext
      exact ⟨fun u=>inject x j i (u.symm.trans e), fun t=>by rw [t];exact e⟩
    simp only [M,q]
    rw [pick axes nodup i,if_pos (member i)]; exact Nat.le_refl _
  · have a(j:Axis):y≠step x j:=fun p=>hit ⟨j,p⟩
    simp [M,a,const]

def skip (f:Axis→Nat) (i:Axis):=total axes fun j=>if j=i then 0 else f j
theorem off (f:Axis→Nat) (i:Axis):skip f i+f i=total axes f:=by
  have e:=pick axes nodup i f
  rw [if_pos (member i)] at e
  unfold skip
  rw [←e,←add];apply totalCong;intro j _;by_cases h:j=i <;>simp [h]

theorem source (g r:Graph) (k:Axis) (keep:agrees g r k) (z:0<delta r g):
    ∃ x∈V,∃ a,a≠k ∧ on g x a=true ∧ on r x a=false:=by
  apply Classical.byContradiction
  intro no
  have p(x:Nat)(hx:x∈V)(a:Axis):on (extras r g) x a=false:=by
    change (on g x a && !on r x a)=false
    cases h:on g x a <;>cases u:on r x a <;>try rfl
    by_cases e:a=k
    · subst a;have t:=keep x hx;simp_all
    · exact (no ⟨x,hx,a,e,h,u⟩).elim
  have empty(a:Axis):dir (on (extras r g)) a=0:=by
    have u:=totalCong V _ (fun _=>0) (fun x hx=>congrArg Bool.toNat (p x hx a))
    simpa only [const,Nat.mul_zero,dir]using u
  have w:totD (on (extras r g))=0:=by
    unfold totD
    rw [show dir (on (extras r g))=(fun _=>0) from funext empty,const]
    simp
  have t:totD (on (extras r g))=2*delta r g:=countG _
  omega

theorem costTwin (E:Lab) (s:steady E) (k a:Axis) (ne:a≠k) (x:Nat) (hx:x∈V):
    4*twin (shape E k a x)≤verFaces E k twin:=by
  have eq:twin (shape E k a (step x a))=twin (shape E k a x):=by
    have u:E (step (step x a) k) a=E (step x k) a:=by rw [commute,s]
    simp only [twin,shape,u,s x a,twice]
    rw [Bool.and_comm (E (step x a) k)]
  have q:=pair V List.nodup_range x (step x a) hx (small x a hx) (stepNe x a)
    (fun y=>twin (shape E k a y))
  rw [eq] at q
  let F:=fun i=>census E k i twin
  change _+_≤F a at q
  have h:=pair axes nodup a k (member a) (member k) ne F
  have b:=verCount F k
  change _≤box (ver k F)
  omega
end Sites75
end

-- phase76/Edge76.lean
section

namespace Edge76
open Core75 Fold75 Degree75 Sites75
set_option maxHeartbeats 1400000
abbrev Key:= Axis × Nat
def slot (x:Nat) (i:Axis) : Key:=(i,if x.testBit i.val then step x i else x)
def lower (d:Axis):=V.filter fun x=> !x.testBit d.val
def valid (e:Key):=e.2∈lower e.1
def value (g:Graph) (e:Key):=on g e.2 e.1
def w (g:Graph) (e:Key):=(value g e).toNat
def sum (f:Key→Nat):=total axes fun i=>total (lower i) fun x=>f (i,x)
theorem mass (g:Graph):sum (w g)=edgeCount g:=rfl
theorem bit (x:Nat) (i:Axis):(step x i).testBit i.val= !(x.testBit i.val):=by
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
theorem stay (x:Nat) (i d:Axis) (ne:i≠d):(step x i).testBit d.val=x.testBit d.val:=by
  have e:i.val≠d.val:=fun z=>ne (Fin.ext z)
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e]
theorem get (g:Graph) (x:Nat) (i:Axis) : value g (slot x i)=on g x i:=by
  cases h:x.testBit i.val <;>simp [value,slot,h,same]
theorem ends (x:Nat) (i:Axis) : slot (step x i) i=slot x i:=by
  cases h:x.testBit i.val <;>simp [slot,bit,h,twice]
theorem good (x:Nat) (i:Axis) (v:x∈V):valid (slot x i):=by
  cases h:x.testBit i.val <;>simp [valid,slot,lower,bit,h,v,small x i v]
theorem site (p:Key) (h:valid p):p.2∈V:=(List.mem_filter.mp h).1
theorem home (p:Key) (h:valid p):slot p.2 p.1=p:=by
  obtain ⟨i,x⟩:=p
  have e:x.testBit i.val=false:=by simpa using (List.mem_filter.mp h).2
  simp [slot,e]
theorem points (x y:Nat) (i j:Axis) (z:slot x i=slot y j):
    i=j ∧ (x=y ∨ step x i=y):=by
  have e:i=j:=congrArg Prod.fst z
  subst j
  have a:=congrArg Prod.snd z
  cases p:x.testBit i.val <;>cases q:y.testBit i.val <;>simp [slot,p,q] at a
  · exact ⟨rfl,.inl a⟩
  · exact ⟨rfl,.inr (by rw [a,twice])⟩
  · exact ⟨rfl,.inr a⟩
  · exact ⟨rfl,.inl (by rw [←twice x i,a,twice])⟩

theorem plus (f g:Key→Nat):sum (fun t=>f t+g t)=sum f+sum g:=by simp only [sum,add]
theorem le (f g:Key→Nat) (h:∀ e,valid e → f e ≤ g e):sum f≤sum g:=by
  apply totalLe; intro i _
  apply totalLe; intro x hx;exact h (i,x) hx
theorem eq (f g:Key→Nat) (h:∀ e,valid e → f e=g e):sum f=sum g:=by
  apply totalCong;intro i _
  apply totalCong;intro x hx;exact h (i,x) hx

def single (e:Key) (n:Nat) : Key→Nat:=fun p=>if p=e then n else 0
theorem singles (e:Key) (v:valid e) (n:Nat):sum (single e n)=n:=by
  obtain ⟨i,x⟩:=e
  have u (a:Axis) : total (lower a) (fun b=>single (i,x) n (a,b))= if a=i then n else 0:=by
    by_cases t:a=i
    · subst a
      simp only [single,Prod.mk.injEq,true_and,if_true]
      have nd:(lower i).Nodup:=List.nodup_range.filter _
      change x∈lower i at v
      rw [pick _ nd x,if_pos v]
    · simp [single,t,const]
  unfold sum; simp only [u]
  rw [pick axes nodup i,if_pos (member i)]
theorem pair (a b:Key) (u:valid a) (v:valid b) (diff:a≠b) (f:Key→Nat):f a+f b≤sum f:=by
  have t:=le (fun x=>single a (f a) x+single b (f b) x) f
    (by intro t _; by_cases p:t=a <;>by_cases q:t=b <;>simp_all [single])
  rwa [plus,singles a u,singles b v] at t
theorem second (g:Graph) (e:Key) (v:valid e) (size:2≤edgeCount g):
    ∃ t,valid t ∧ t≠e ∧ value g t=true:=by
  apply Classical.byContradiction
  intro no
  have s:=le (w g) (single e 1) (by
    intro t z
    by_cases p:t=e
    · subst t;cases x:value g e <;>simp [single,w,x]
    · have u:value g t=false:=by
        cases h:value g t
        · rfl
        · exact (no ⟨t,z,p,h⟩).elim
      simp [w,u])
  rw [singles e v,mass] at s
  omega

theorem double (f:Key→Nat) :
    total axes (fun i=>total V fun x=>f (slot x i))=2*sum f:=by
  unfold sum
  rw [←scale];apply totalCong;intro i _
  unfold lower;rw [filtered]
  let F:=fun x=>if !x.testBit i.val then f (i,x) else 0
  have p:total V (fun x=>f (slot x i))=total V F + total V (fun x=>F (step x i)):=by
    rw [←add];apply totalCong;intro x _
    cases h:x.testBit i.val <;>simp [F,slot,bit,h]
  rw [repeatSum] at p
  change _=2*total V F
  omega
end Edge76
end

-- phase76/Budget76.lean
section
namespace Budget76
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

def TT (r:Graph) (k:Axis) (e:Key):= on r e.2 k && on r (step e.2 e.1) k
theorem tt (r:Graph) (k:Axis) (x:Nat) (a:Axis):
    TT r k (slot x a) = (on r x k && on r (step x a) k):=by
  cases h:x.testBit a.val <;>simp [TT,slot,h,twice,Bool.and_comm]

def yes (r:Graph) (k:Axis) (q:Graph) (e:Key):= (TT r k e && value q e).toNat
def uncharged (g r:Graph) (k:Axis) (e:Key):= (!(TT r k e) && value (extras g r) e).toNat
def waste (g r:Graph) (k:Axis):=sum (uncharged g r k)+sum (yes r k (extras r g))

theorem plusYes (g r:Graph) (k:Axis):
    sum (yes r k (extras g r))+sum (uncharged g r k)=delta g r:=by
  change _+_=sum (w (extras g r))
  rw [←Edge76.plus]
  apply Edge76.eq;intro t _
  unfold uncharged yes
  change _= (value (extras g r) t).toNat
  cases TT r k t <;>simp

def count (u:Key→Nat) (i:Axis):=total V fun x=>u (slot x i)
theorem extra (a b:Graph) (x:Nat) (i:Axis):
    on (extras a b) x i=(on b x i && !on a x i):=rfl

theorem accounting (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k):
    verFaces (on r) k solid + 8*waste g r k ≤ verFaces (on r) k twin + 8*delta g r:=by
  let A:=yes r k (extras g r)
  let R:=yes r k (extras r g)
  have point (j:Axis) (ne:j≠k) (x:Nat) (hx:x∈V):
      solid (shape (on r) k j x)+R (slot x j)+R (slot (step x k) j) ≤
      twin (shape (on r) k j x)+A (slot x j)+A (slot (step x k) j):=by
    have t:on r (step (step x k) j) k=on r (step x j) k:=by rw [commute,same]
    have z:=noSolid g sq k j (Ne.symm ne) x hx
    unfold shape at z
    rw [←keep x hx,←keep _ (small x j hx)] at z
    have f:∀u v a b c d:Bool,solid (u,v,a,b)=0 →
        solid (u,v,c,d)+((u&&v)&&(a&& !c)).toNat+((u&&v)&&(b&& !d)).toNat≤
        twin (u,v,c,d)+((u&&v)&&(c&& !a)).toNat+((u&&v)&&(d&& !b)).toNat:=by decide +kernel
    simp only [A,R,yes,shape,tt,get,extra,t,same]
    exact f _ _ _ _ _ _ z
  have q(j:Axis)(ne:j≠k):
      census (on r) k j solid+2*count R j≤census (on r) k j twin+2*count A j:=by
    have w:=totalLe V _ _ (point j ne)
    simp only [add] at w
    rw [repeatSum (fun x=>R (slot x j)) k,repeatSum (fun x=>A (slot x j)) k] at w
    change census (on r) k j solid+count R j+count R j≤census (on r) k j twin+count A j+count A j at w
    omega
  have p (a b:Axis):
      vf (on r) k solid a b + 2*ver k (count R) a b ≤
      vf (on r) k twin a b + 2*ver k (count A) a b :=by
    by_cases u:a=k <;>by_cases v:b=k <;>simp [vf,ver,u,v,q]
  have z:=monoBox _ _ p
  simp only [Balance75.plus,times] at z
  change verFaces (on r) k solid+2*box (ver k (count R)) ≤ verFaces (on r) k twin+2*box (ver k (count A)) at z
  have h:=verCount (count R) k
  have i:=verCount (count A) k
  have j:count R k=0:=by
    have f(x:Nat)(hx:x∈V):R (slot x k)=0:=by
      simp [R,yes,get,extra,keep x hx]
    unfold count;rw [totalCong _ _ (fun _=>0) f,const];simp
  have a:total axes (count A)=2*sum A:=double _
  have b:total axes (count R)=2*sum R:=double _
  have c:sum A+sum (uncharged g r k)=delta g r:=plusYes _ _ _
  change _+8*(sum (uncharged g r k)+sum R)≤_
  omega

theorem cost (g r:Graph) (sq:free g) (k:Axis) (keep:agrees g r k) (odd:oddShores r k):
    24*edgeCount g+12*delta g r+7*Q (on r)+Q (fold (on r) k)+
      12*waste g r k ≤16384+24*delta r g:=by
  have e:=identity r k
  have z:=accounting g r sq k keep
  have h:=oddFold r k odd
  have l:=difference g r
  dsimp only at e
  omega

end Budget76
end

-- phase77/five/Payers77.lean
section
namespace Payers77
open Core75 Fold75 Degree75 Balance75 Bound75 Repair75 Edge76 Budget76
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

set_option genInjectivity false in
structure Instance where
  g : Graph
  r : Graph
  k : Axis
  sq : free g
  large : 683≤edgeCount g
  keep : agrees g r k
  odd : oddShores r k
  three : delta r g=3

namespace Instance
def E (p:Instance):=on p.r
def F (p:Instance):=fold p.E p.k
def fee (p:Instance)(x:Nat):=charge (atV p.E x)
def a (p:Instance):=delta p.g p.r
def W (p:Instance):=waste p.g p.r p.k
def cut (p:Instance) (x:Nat) (i:Axis):=
  x∈V ∧ i≠p.k ∧ on p.g x i=true ∧ p.E x i=false
def buy (p:Instance) (e:Key):=valid e ∧ value (extras p.g p.r) e=true
def mark (p:Instance) (x:Nat) (i:Axis):=(TT p.r p.k (slot x i)).toNat

theorem limit (p:Instance):12*p.a+7*Q p.E+Q p.F+12*p.W ≤64:=by
  have q:=Budget76.cost p.g p.r p.sq p.k p.keep p.odd
  have n:=p.three
  have l:=p.large
  simp only [a,F,E,W]
  omega

theorem reverse (p:Instance) (c:p.cut x i): p.cut (step x i) i:=
  ⟨small x i c.1,c.2.1,(same _ _ _).trans c.2.2.1,(same _ _ _).trans c.2.2.2⟩
theorem debit (p:Instance) (c:p.cut x i):
    yes p.r p.k (extras p.r p.g) (slot x i)=p.mark x i:=by
  have n:on p.r x i=false:=c.2.2.2
  simp [yes,get,extra,c.2.2.1,n,mark]

theorem twoCuts (p:Instance):
    ∃ x i y j,p.cut x i ∧ p.cut y j ∧ slot x i≠slot y j:=by
  obtain ⟨x,h,i,a,b,c⟩:=Sites75.source p.g p.r p.k p.keep (by rw [p.three];decide)
  obtain ⟨z,v,t,u⟩:=second (extras p.r p.g) (slot x i) (good _ _ h)
    (show 2≤delta p.r p.g by rw [p.three];decide)
  change (on p.g z.2 z.1 && !on p.r z.2 z.1)=true at u
  have q:on p.g z.2 z.1=true ∧ p.E z.2 z.1=false:=by simpa [E] using u
  have m:z.1≠p.k:=by
    intro f
    rw [f,p.keep _ (site z v)] at u
    cases e:on p.g z.2 p.k <;>simp [e] at u
  exact ⟨x,i,z.2,z.1,⟨h,a,b,c⟩,⟨site z v,m,q⟩,by rw [home z v];exact Ne.symm t⟩

theorem doubleMark (p:Instance) (b:p.cut x i) (c:p.cut y j)(ne:slot x i≠slot y j):
    p.mark x i+p.mark y j≤p.W:=by
  have z:=pair _ _ (good _ _ b.1) (good _ _ c.1) ne (yes p.r p.k (extras p.r p.g))
  rw [p.debit b,p.debit c]at z
  unfold W waste;omega

def overlap (p:Instance)(x:Nat)(i b:Axis):=
   b≠i ∧ b≠p.k ∧ p.E x b=true ∧ p.E (step x i) b=true
instance (p:Instance) (x i b):Decidable (p.overlap x i b):=by unfold overlap;infer_instance
def hit (p:Instance)(x:Nat)(i b:Axis):= if p.overlap x i b then 1 else 0
def hole (p:Instance)(x:Nat)(i b:Axis):=if b≠i ∧ b≠p.k ∧
  p.E x b=false ∧ p.E (step x i) b=false then 1 else 0
def arms (p:Instance)(x:Nat)(i:Axis):=total axes (p.hit x i)
def nils (p:Instance)(x:Nat)(i:Axis):=total axes (p.hole x i)
def cross (p:Instance)(x:Nat)(i:Axis):= (p.E x p.k).toNat+(p.E (step x i) p.k).toNat
theorem sumDeg (p:Instance) (c:p.cut x i) :
    atV p.E x+atV p.E (step x i)+p.nils x i=6+p.arms x i+p.cross x i:=by
  have q(b:Axis):(p.E x b).toNat+(p.E (step x i) b).toNat+p.hole x i b+
      (if b=i then 1 else 0)+(if b=p.k then 1 else 0)=
      1+p.hit x i b+(if b=p.k then p.cross x i else 0):=by
    by_cases t:b=i
    · subst b;simp [hit,hole,overlap,c.2.2.2,(p.reverse c).2.2.2,c.2.1]
    by_cases s:b=p.k
    · subst b;simp [hit,hole,overlap,t,cross];omega
    cases h:p.E x b <;>cases e:p.E (step x i) b <;>simp [hit,hole,overlap,s,t,h,e]
  have m:=totalCong axes _ _ (fun b _=>q b)
  simp only [add,const,axLen,pick axes Sites75.nodup,if_pos (Sites75.member _)]at m
  change atV p.E x+atV p.E (step x i)+p.nils x i+1+1=8+p.arms x i+p.cross x i at m
  omega

theorem crossMark (p:Instance)(x:Nat)(i:Axis):
    p.cross x i≤1+p.mark x i ∧ p.mark x i≤1:=by
  unfold cross mark E
  rw [tt];cases on p.r x p.k <;>cases on p.r (step x i) p.k <;>decide
end Instance
end Payers77



namespace Payers77.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Budget76
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def target (x:Nat)(i j:Axis)(e:Key) :=
  e=slot x j ∨ e=slot (step x i) j ∨ e=slot (step x j) i
theorem tag (x:Nat)(i j l:Axis)(e:Key)(ji:j≠i)(li:l≠i)
    (u:target x i j e)(v:target x i l e):j=l:=by
  have back (q:slot (step x j) i=slot (step x l) i):j=l:=by
    obtain ⟨_,z|z⟩:=points _ _ _ _ q
    · exact Sites75.inject _ _ _ z
    · have h:=congrArg (fun t=>t.testBit i.val) z
      simp only [bit,Edge76.stay x j i ji,Edge76.stay x l i li] at h
      cases p:x.testBit i.val <;>simp [p] at h
  rcases u with u|u|u <;>rcases v with v|v|v
  all_goals first
   | exact back (u.symm.trans v)
   | have q:=congrArg Prod.fst (u.symm.trans v);simp only [slot] at q;first | exact q | exact (ji q).elim | exact (li q.symm).elim

theorem forces (p:Instance)(c:p.cut x i)(u:p.overlap x i b):p.E (step x b) i=true:=by
  have a:=p.odd x (List.mem_range.mp c.1) i b (Ne.symm u.1) c.2.1 u.2.1
  change even (p.E x i,p.E (step x b) i,p.E x b,p.E (step x i) b)=false at a
  cases z:p.E (step x b) i <;>simp [even,u.2.2.1,u.2.2.2,z,c.2.2.2] at *

def payer (p:Instance)(x:Nat)(i b:Axis):Key:=
  if on p.g x b=false then slot x b else
  if on p.g (step x i) b=false then slot (step x i) b else slot (step x b) i

theorem aimed (p:Instance)(x:Nat)(i b:Axis):target x i b (p.payer x i b):=by
  unfold payer target
  split
  · exact .inl rfl
  split
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)

theorem buys (p:Instance)(c:p.cut x i)(u:p.overlap x i b):p.buy (p.payer x i b):=by
  have go (t:Nat)(ht:t∈V)(d:Axis)(v:p.E t d=true)(no:on p.g t d=false):
      p.buy (slot t d):=by
    refine ⟨good _ _ ht,?_⟩
    change on p.r t d=true at v
    simp [get,extra,no,v]
  unfold payer
  split
  · exact go _ c.1 _ u.2.2.1 (by assumption)
  split
  · exact go _ (small _ _ c.1) _ u.2.2.2 (by assumption)
  · refine go _ (small _ _ c.1) _ (p.forces c u) ?_
    have t:=p.sq x (List.mem_range.mp c.1) i b (Ne.symm u.1)
    cases z:on p.g (step x b) i <;>simp_all [c.2.2.1]

def paid (p:Instance)(x:Nat)(i:Axis)(e:Key):=
   ∃b,p.overlap x i b ∧ e=p.payer x i b
def tally (p:Instance)(x:Nat)(i:Axis)(e:Key):=
   total axes (fun b=>single (p.payer x i b) (p.hit x i b) e)

theorem absent (p:Instance)(h:¬p.paid x i e):p.tally x i e=0:=by
  have z(b:Axis):single (p.payer x i b) (p.hit x i b) e=0:=by
    by_cases a:p.overlap x i b
    · have t:e≠p.payer x i b:=fun r=>h ⟨b,a,r⟩
      simp [single,t]
    · simp [single,hit,a]
  simp [tally,z,const]

theorem once (p:Instance)(h:p.paid x i e):p.tally x i e=1:=by
  obtain ⟨b,a,q⟩:=h
  have z(j:Axis):single (p.payer x i j) (p.hit x i j) e=if j=b then 1 else 0:=by
    by_cases s:j=b
    · subst j;simp [single,hit,a,q]
    by_cases u:p.overlap x i j
    · have t:e≠p.payer x i j:=fun r=>s (tag x i j b e u.1 a.1
           (by rw [r];exact p.aimed _ _ _) (by rw [q];exact p.aimed _ _ _))
      simp [single,t,s]
    · simp [single,s,hit,u]
  unfold tally
  simp only [z]
  rw [pick axes Sites75.nodup,if_pos (Sites75.member b)]

theorem flow (p:Instance)(c:p.cut x i):sum (p.tally x i)=p.arms x i:=by
  have z (j:Axis):sum (single (p.payer x i j) (p.hit x i j))=p.hit x i j:=by
    by_cases u:p.overlap x i j
    · exact singles _ (p.buys c u).1 _
    · simp [hit,u,single,sum,const]
  have sw (f:Axis→Key→Nat) : sum (fun t=>total axes fun j=>f j t)=total axes (fun j=>sum (f j)):=by
    unfold sum
    have k (b:Axis):total (lower b) (fun x=>total axes fun j=>f j (b,x))=
        total axes (fun j=>total (lower b) fun x=>f j (b,x)):=swapTotals _ _ _
    simp only [k];rw [swapTotals]
  unfold tally arms
  rw [sw]
  exact totalCong _ _ _ (fun j _=>z j)

theorem pays (p:Instance)(c:p.cut x i):p.arms x i≤p.a ∧
    (p.arms x i=p.a → ∀ e,p.buy e→p.paid x i e):=by
  let f:=w (extras p.g p.r)
  have v:sum f=p.a:=rfl
  have cover (e:Key)(_:valid e):p.tally x i e≤f e:=by
    by_cases h:p.paid x i e
    · rw [p.once h]
      obtain ⟨b,u,q⟩:=h
      have z: value (extras p.g p.r) e=true:=by rw [q];exact (p.buys c u).2
      simp [f,w,z]
    · rw [p.absent h];omega
  have h:=le _ _ cover
  rw [v,p.flow c] at h
  refine ⟨h,?_⟩
  intro u e b
  by_cases hit:p.paid x i e
  · exact hit
  have t:=le (fun z=>p.tally x i z+single e 1 z) f (by
    intro z hz;by_cases m:z=e
    · subst z;simp [p.absent hit,single,f,w,b.2]
    · simpa only [single,if_neg m,Nat.add_zero] using cover z hz)
  rw [Edge76.plus,singles e b.1,p.flow c,v,u] at t
  omega

end Payers77.Instance


namespace Payers77.Instance
open Core75 Fold75 Degree75 Repair75 Edge76 Budget76
theorem meetNils (p : Instance) (u : p.cut x i) (v : p.cut x j) (ne : i ≠ j) :
    1 ≤ p.nils x i + p.nils x j := by
  have q := p.odd x (List.mem_range.mp u.1) i j ne u.2.1 v.2.1
  change even (shape p.E i j x) = false at q
  have s := Sites75.one axes Sites75.nodup j (Sites75.member j) (p.hole x i)
  have t := Sites75.one axes Sites75.nodup i (Sites75.member i) (p.hole x j)
  change p.hole x i j ≤ p.nils x i at s
  change p.hole x j i ≤ p.nils x j at t
  have r : p.hole x i j + p.hole x j i = 1 := by
    cases a : p.E (step x i) j <;> cases b : p.E (step x j) i <;>
      simp [Instance.hole, shape, even, a, b, ne, Ne.symm ne, u.2.1, v.2.1,
        u.2.2.2,v.2.2.2] at q ⊢
  omega


theorem third (p:Instance)(c:p.cut x i)(d:p.cut y j):
    ∃ z a,p.cut z a ∧ slot x i≠slot z a ∧ slot y j≠slot z a:=by
  apply Classical.byContradiction;intro no
  have v:=le (w (extras p.r p.g)) (fun e=>single (slot x i) 1 e+single (slot y j) 1 e) (by
    intro e he
    cases t:value (extras p.r p.g) e
    · simp [w,t]
    by_cases s:e=slot x i
    · unfold single w;dsimp only;rw [if_pos s,t,Bool.toNat_true];omega
    by_cases u:e=slot y j
    · unfold single w;dsimp only;rw [if_pos u,t,Bool.toNat_true];omega
    have q:on p.g e.2 e.1=true ∧ p.E e.2 e.1=false:=by
      change (on p.g e.2 e.1 && !on p.r e.2 e.1)=true at t
      simpa [E] using t
    have a:e.1≠p.k:=by
      intro f;rw [f] at q
      have h:=p.keep _ (site e he);simp [E,h,q.1] at q
    exact (no ⟨e.2,e.1,⟨site _ he,a,q⟩,by rw [home _ he];exact Ne.symm s,
      by rw [home _ he];exact Ne.symm u⟩).elim)
  rw [mass,Edge76.plus,singles _ (good _ _ c.1),singles _ (good _ _ d.1)] at v
  change delta p.r p.g≤2 at v
  have t:=p.three;omega

theorem buyPaid (p:Instance)(c:p.cut x i)(h:p.paid x i e):p.buy e:=by
  obtain ⟨b,t,rfl⟩:=h;exact p.buys c t

theorem overlapCost (p:Instance)(c:p.cut x i)(d:p.cut y j)(f:Key→Nat)
    (bd:∀ e,p.paid x i e→p.paid y j e→1≤f e):
    p.arms x i+p.arms y j≤p.a+sum f:=by
  have h:=le (fun e=>p.tally x i e+p.tally y j e) (fun e=>w (extras p.g p.r) e+f e) (by
    intro e _
    by_cases u:p.paid x i e <;>by_cases v:p.paid y j e
    · have m:=bd e u v
      simp only [p.once u,p.once v,w,(p.buyPaid c u).2,Bool.toNat_true];omega
    · simp [p.once u,p.absent v,w,(p.buyPaid c u).2]
    · simp [p.absent u,p.once v,w,(p.buyPaid d v).2]
    · simp [p.absent u,p.absent v])
  rw [plus,plus,p.flow c,p.flow d,mass] at h
  exact h

theorem common (p:Instance)(c:p.cut x i)(d:p.cut y j)(bd:p.a<p.arms x i+p.arms y j):
    ∃ e,p.paid x i e∧p.paid y j e:=by
  apply Classical.byContradiction;intro no
  have v:=p.overlapCost c d (fun _=>0) (fun e h t=>(no ⟨e,h,t⟩).elim)
  simp [sum,const] at v;omega

theorem couple (p:Instance)(c:p.cut x i)(d:p.cut y j)(bd:p.a+1<p.arms x i+p.arms y j):
    ∃ e f,e≠f ∧ p.paid x i e ∧ p.paid y j e ∧ p.paid x i f ∧ p.paid y j f:=by
  obtain ⟨e,h,t⟩:=p.common c d (by omega)
  apply Classical.byContradiction;intro no
  have v:=p.overlapCost c d (single e 1) (by
    intro f a b;by_cases eq:e=f
    · simp [single,eq]
    · exact (no ⟨e,f,eq,h,t,a,b⟩).elim)
  rw [singles e (p.buyPaid c h).1] at v;omega

theorem zeroBuy (p:Instance)(z:p.W=0)(h:p.buy e):TT p.r p.k e=true:=by
  cases t:TT p.r p.k e
  · have u:=le (single e 1) (uncharged p.g p.r p.k) (by
      intro f _;by_cases eq:f=e <;>simp [single,uncharged,eq,t,h.2])
    rw [singles _ h.1] at u
    unfold W waste at z;omega
  · rfl
theorem smallCross (p:Instance)(z:p.W=0)(c:p.cut x i):p.cross x i≤1:=by
  obtain ⟨y,j,d,ne,_⟩:=p.third c c
  have l:=p.doubleMark c d ne
  have t:=p.crossMark x i
  omega
theorem orient (p:Instance)(c:p.cut x i)(t:p.cross x i=1):
    ∃ y,p.cut y i ∧ slot y i=slot x i ∧ p.E y p.k=true ∧ p.E (step y i) p.k=false:=by
  unfold cross at t
  cases u:p.E x p.k <;>cases v:p.E (step x i) p.k <;>simp [u,v] at t
  · exact ⟨_,p.reverse c,ends _ _,v,by rw [twice];exact u⟩
  · exact ⟨x,c,rfl,u,v⟩
end Payers77.Instance

end

-- phase76/geometry/Geometry76.lean
section
namespace Geometry76
open Core75 Fold75 Bound75 Edge76
set_option maxHeartbeats 900000
def pays (K:Graph)(k:Axis)(x:Nat)(i d:Axis)(a:Key):Prop:=
  d≠k ∧ d≠i ∧ on K x d=true ∧ on K (step x i) d=true ∧ on K (step x d) i=true ∧
  (a=slot x d ∨ a=slot (step x d) i)

theorem back {x y:Nat}{d:Axis}(e:step x d=y):step y d=x:=by rw [←e,twice]
theorem different (x:Nat)(a:Axis): step x a≠x:=by
  intro h
  have z:=bit x a
  rw [h] at z
  cases b:x.testBit a.val <;> simp [b] at z
theorem one {x:Nat}{a b:Axis}(e:step x a=step x b):a=b:=by
  by_cases t:a=b
  · exact t
  have z:=bit x a
  rw [e,stay _ _ _ (Ne.symm t)] at z
  cases h:x.testBit a.val <;> simp [h] at z
theorem diagonal {x:Nat}{a b c:Axis}(ab:a≠b)(e:step (step x a) b=step x c):False:=by
  by_cases t:c=a
  · exact different (step x a) b (by simpa [t] using e)
  have z:=congrArg (fun y:Nat=>y.testBit a.val) e
  simp only [stay _ _ _ (Ne.symm ab),bit,stay _ _ _ t] at z
  cases h:x.testBit a.val <;>simp [h] at z
theorem diamond {x:Nat}{a b c d:Axis}(ab:a≠b)(ac:a≠c)
    (e:step (step x a) b=step (step x c) d):a=d ∧ b=c:=by
  have t:d=a:=by
    by_cases s:d=a
    · exact s
    have z:=congrArg (fun y:Nat=>y.testBit a.val) e
    simp only [stay _ _ _ (Ne.symm ab),bit,stay _ _ _ s,stay _ _ _ (Ne.symm ac)] at z
    cases h:x.testBit a.val <;>simp [h] at z
  rw [t,commute x a b] at e
  exact ⟨t.symm,one (by rw [←twice (step x b) a,e,twice])⟩

theorem common {K:Graph}{k:Axis}{x z:Nat}{i d f:Axis}{a:Key}
    (ne:x≠z)(off:on K z i=false)
    (p:pays K k x i d a)(q:pays K k z i f a):
    step x d=step z f ∨ step x d=step (step z i) f:=by
  obtain ⟨_,di,_,_,onx,h⟩:=p
  obtain ⟨_,fi,_,_,_,u⟩:=q
  rcases h with h|h <;>rcases u with u|u
  all_goals have v:=points _ _ _ _ (h.symm.trans u)
  · rcases v.2 with t|t
    · exact (ne t).elim
    · rw [t,off] at onx;contradiction
  · exact (di v.1).elim
  · exact (fi v.1.symm).elim
  · rcases v.2 with e|e
    · exact .inl e
    · exact .inr ((back e).symm.trans (commute z f i))
theorem sameBit {x z:Nat}{i d f:Axis}(di:d≠i)(fi:f≠i)(e:step x d=step z f):
    x.testBit i.val=z.testBit i.val:=by rw [←stay x d i di, e,stay _ _ _ fi]
theorem side {K:Graph}{k:Axis}{x z:Nat}{i d f:Axis}{a:Key}
    (ne:x≠z)(off:on K z i=false)
    (p:pays K k x i d a)(q:pays K k z i f a):
    let t:=if x.testBit i.val=z.testBit i.val then z else step z i
    step x d=step t f ∧ on K t f=true:=by
  dsimp only
  rcases common ne off p q with h|h
  · rw [if_pos (sameBit p.2.1 q.2.1 h)]
    exact ⟨h,q.2.2.1⟩
  · have v:=sameBit p.2.1 q.2.1 h
    rw [bit] at v
    have w:x.testBit i.val≠z.testBit i.val:=by
      rw [v];cases z.testBit i.val <;> decide
    rw [if_neg w]
    exact ⟨h,q.2.2.2.1⟩
theorem parallel {K:Graph}{k:Axis}{x z:Nat}{i d e f l:Axis}{a b:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z i)(off:on K z i=false)
    (odd:oddShores K k)(de:d≠e)
    (p:pays K k x i d a)(q:pays K k z i f a)
    (r:pays K k x i e b)(s:pays K k z i l b):False:=by
  let t:=if x.testBit i.val=z.testBit i.val then z else step z i
  have ne:x≠t:=by unfold t;split <;>assumption
  have h:step x d=step t f ∧ on K t f=true:=side neq off p q
  have j:step x e=step t l ∧ on K t l=true:=side neq off r s
  have df:d≠f:=by
    intro eq
    have w:=back h.1
    rw [eq,twice] at w
    exact ne w.symm
  have u:step (step x d) f=step (step x e) l:=by rw [h.1,j.1,twice,twice]
  obtain ⟨d1,e1⟩:=diamond df de u
  subst f
  subst l
  have w:=odd x loc d e de p.1 r.1
  have ha:on K (step x d) e=true:=by rw [h.1,same,h.2]
  have hb:on K (step x e) d=true:=by rw [j.1,same,j.2]
  simp [even,shape,p.2.2.1,r.2.2.1,ha,hb] at w

def mixed (x z:Nat)(j f:Axis)(a:Key):Prop:=
  a=slot x j ∧ (step z f=x ∨ step z f=step x j)

theorem classify {K:Graph}{k:Axis}{x z:Nat}{i j d f:Axis}{a:Key}
    (ne:x≠z)(ij:i≠j)(p:pays K k x i d a)(q:pays K k z j f a):
    (step x d=z ∧ step z f=x) ∨ mixed x z j f a ∨ mixed z x i d a:=by
  rcases p.2.2.2.2.2 with h|h <;>rcases q.2.2.2.2.2 with u|u
  · obtain ⟨t,v|v⟩:=points _ _ _ _ (h.symm.trans u)
    · exact (ne v).elim
    · exact .inl ⟨v,by rw [←t,back v]⟩
  · obtain ⟨t,v⟩:=points _ _ _ _ (h.symm.trans u)
    subst d
    exact .inr (.inl ⟨h,v.imp Eq.symm Eq.symm⟩)
  · obtain ⟨t,v⟩:=points _ _ _ _ (u.symm.trans h)
    subst f
    exact .inr (.inr ⟨u,v.imp Eq.symm Eq.symm⟩)
  · exact (ij (points _ _ _ _ (h.symm.trans u)).1).elim

theorem sameBlock {x z:Nat}{d f j:Axis}{b:Key}
    (s:step z d=x)(df:d≠f)(fj:f≠j)(mix:mixed x z j f b):False:=by
  rcases mix.2 with h|h
  · exact df (one (s.trans h.symm))
  · have e:step (step z f) j=step z d:=by rw [h,twice,s]
    exact diagonal fj e

theorem noLink {K:Graph}{k:Axis}{x z:Nat}{i j d e f l:Axis}{b:Key}
    (ne:x≠z)(ij:i≠j)(de:d≠e)(fl:f≠l)
    (r:pays K k x i e b)(s:pays K k z j l b)
    (t:step x d=z ∧ step z f=x):False:=by
  rcases classify ne ij r s with v|v|v
  · exact de (one (t.1.trans v.1.symm))
  · exact sameBlock t.2 fl s.2.1 v
  · exact sameBlock t.1 de r.2.1 v

theorem adjacent {k:Axis}{x z:Nat}{i j d f:Axis}{a b:Key}
    (other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (ij:i≠j)(dk:d≠k)(fk:f≠k)(fj:f≠j)
    (p:mixed x z j f a)(q:mixed z x i d b):
    ∃l,l≠i ∧ l≠j ∧ l≠k ∧ step x l=z:=by
  have deliver (l:Axis)(lk:l≠k)(hx:step x l=z):
      ∃l,l≠i ∧ l≠j ∧ l≠k ∧ step x l=z:=
    ⟨l,fun e=>end1 (e ▸ hx),fun e=>other (back (e ▸ hx)).symm,lk,hx⟩
  rcases p.2 with h|h
  · exact deliver f fk (back h)
  rcases q.2 with u|u
  · exact deliver d dk u
  have eqn:step (step x j) f=step (step x d) i:=by rw [←h,u,twice,twice]
  by_cases jd:j=d
  · subst d
    exact (end2 (by rw [←twice z i,←u,commute (step x j) i j,twice])).elim
  · exact (ij (diamond (Ne.symm fj) jd eqn).1.symm).elim

theorem two {K:Graph}{k:Axis}{x z:Nat}{i j d e f l:Axis}{a b:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (off:on K z j=false)(odd:oddShores K k)(ab:a≠b)(de:d≠e)(fl:f≠l)
    (p:pays K k x i d a)(q:pays K k z j f a)
    (r:pays K k x i e b)(s:pays K k z j l b):
    i≠j ∧ ∃ c,c≠i ∧ c≠j ∧ c≠k ∧ step x c=z ∧
      ((a=slot x j ∧ b=slot z i) ∨ (b=slot x j ∧ a=slot z i)):=by
  have ij:i≠j:=by
    intro eqn
    subst j
    exact parallel loc neq other off odd de p q r s
  refine ⟨ij,?_⟩
  have pa: mixed x z j f a ∨ mixed z x i d a:=by
    cases classify neq ij p q with
    | inl t=>exact (noLink neq ij de fl r s t).elim
    | inr t=>exact t
  have pb: mixed x z j l b ∨ mixed z x i e b:=by
    cases classify neq ij r s with
    | inl t=>exact (noLink neq ij (Ne.symm de) (Ne.symm fl) p q t).elim
    | inr t=>exact t
  rcases pa with h|h <;>rcases pb with u|u
  · exact (ab (h.1.trans u.1.symm)).elim
  · obtain ⟨c,ci,cj,ck,cz⟩:=adjacent other end1 end2 ij r.1 q.1 q.2.1 h u
    exact ⟨c,ci,cj,ck,cz,.inl ⟨h.1,u.1⟩⟩
  · obtain ⟨c,ci,cj,ck,cz⟩:=adjacent other end1 end2 ij p.1 s.1 s.2.1 u h
    exact ⟨c,ci,cj,ck,cz,.inr ⟨u.1,h.1⟩⟩
  · exact (ab (h.1.trans u.1.symm)).elim

theorem noThird {K:Graph}{k:Axis}{x z:Nat}{i j d e f l g h:Axis}{a b c:Key}
    (loc:x<256)(neq:x≠z)(other:x≠step z j)(end1:step x i≠z)(end2:step x i≠step z j)
    (off:on K z j=false)(odd:oddShores K k)(ab:a≠b)(de:d≠e)(fl:f≠l)
    (p:pays K k x i d a)(q:pays K k z j f a)
    (r:pays K k x i e b)(s:pays K k z j l b)
    (ac:a≠c)(dg:d≠g)(fh:f≠h)(v:pays K k x i g c)(w:pays K k z j h c):
    b=c:=by
  obtain ⟨ij,_,_,_,_,_,u⟩:=two loc neq other end1 end2 off odd ab de fl p q r s
  obtain ⟨_,_,_,_,_,_,t⟩:=two loc neq other end1 end2 off odd ac dg fh p q v w
  rcases u with u|u <;>rcases t with t|t
  · exact u.2.trans t.2.symm
  · exact (ab (t.2.trans u.2.symm)).elim
  · exact (ab (t.1.trans u.1.symm)).elim
  · exact u.1.trans t.1.symm
end Geometry76
end

-- phase76/zero/Field76.lean
section
namespace Field76
open Core75 Fold75 Degree75 Bound75 Sites75
set_option maxRecDepth 4800
set_option maxHeartbeats 700000

def H (k:Axis):=axes.filter (fun a=>decide (a≠k))
theorem HM {k a:Axis}:a∈H k ↔ a≠k:=by simp [H,member]
theorem HL (k:Axis):(H k).length=7:=by
  have u:∀ k:Axis,(H k).length=7:=by decide +kernel
  exact u k
theorem HN (k:Axis):(H k).Nodup:=List.filter_sublist.nodup nodup

def degH (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>(E x a).toNat)
def lack (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>(!E x a).toNat)
theorem missing (E:Lab)(k:Axis)(x:Nat):lack E k x+degH E k x=7:=by
  unfold lack degH
  rw [←add]
  have z:=totalCong (H k) (fun a=>(!E x a).toNat+(E x a).toNat)
    (fun _=>1) (by intro a _; dsimp only;cases E x a <;>rfl)
  rw [z,const,HL]
theorem HV (E:Lab)(k:Axis)(x:Nat):degH E k x+(E x k).toNat=atV E x:=by
  have h:=off (fun a=>(E x a).toNat) k
  unfold degH H
  rw [filtered]
  have v:total axes (fun a=>if decide (a≠k) then (E x a).toNat else 0)=skip (fun a=>(E x a).toNat) k:=by
    apply totalCong;intro a _;by_cases c:a=k <;>simp [c]
  rw [v];exact h

def Odd (E:Lab)(k:Axis)(x:Nat):=∀a∈H k,∀b∈H k,a≠b→even (shape E a b x)=false
def value (E:Lab)(k:Axis)(x:Nat)(a:Axis):=
  if E x a then degH E k (step x a) else lack E k (step x a)

theorem field (E:Lab)(k:Axis)(x:Nat)(st:steady E)(odd:Odd E k x):
    total (H k) (value E k x)=28:=by
  let score:=fun a b=>equal (E x a) (E (step x a) b)
  have eq(a:Axis):total (H k) (score a)=value E k x a:=by
    cases c:E x a <;>simp [value,c,degH,lack,score,equal]
  have v(a:Axis)(ha:a∈H k)(b:Axis)(hb:b∈H k):
      score a b+score b a=1+(if b=a then 1 else 0):=by
    by_cases e:b=a
    · subst b;simp [score,equal,st x a]
    have z:∀ p q r t:Bool,even (p,q,r,t)=false → equal p t+equal r q=1:=by decide +kernel
    rw [if_neg e]
    exact z _ _ _ _ (odd a ha b hb (Ne.symm e))
  have m(a:Axis)(ha:a∈H k):total (H k) (score a)+total (H k) (fun b=>score b a)=8:=by
    have t:=totalCong (H k) _ _ (v a ha)
    simpa only [add,const,HL,pick (H k) (HN k),if_pos ha] using t
  have t:=totalCong (H k) _ _ m
  rw [add,const,HL,swapTotals (H k) (H k) (fun a b=>score b a)] at t
  change total (H k) (fun a=>total (H k) (score a))+total (H k) (fun a=>total (H k) (score a))=56 at t
  simp only [eq] at t
  change total (H k) (value E k x)+total (H k) (value E k x)=56 at t
  omega

theorem sublist (f:α→Nat) {a b:List α} (h:a.Sublist b):total a f≤total b f:=by
  induction h with
  | slnil=>exact Nat.le_refl _
  | cons _ _ ih=>simp only [total,List.map_cons,List.sum_cons] at *;omega
  | cons₂ _ _ ih=>simp only [total,List.map_cons,List.sum_cons] at *;omega

def bad (E:Lab)(x:Nat)(d a:Axis):=(!E (step x a) d).toNat
theorem clique (E:Lab)(k:Axis)(x:Nat)(odd:Odd E k x)(i m:Axis)
    (ik:i≠k)(mk:m≠k)(im:i≠m)(S:List Axis)(sub:S.Sublist (H k))
    (side:∀a∈S,a≠i ∧ a≠m ∧ E x a=true):
    2*(total S (bad E x i)+total S (bad E x m)+total S (fun a=>degH E k (step x a)))+
    S.length*S.length≤15*S.length:=by
  let c:=fun a b=>(!E (step x a) b).toNat
  have cov(a:Axis)(ha:a∈S)(b:Axis)(hb:b∈S):
      1 ≤ c a b+c b a+(if b=a then 1 else 0):=by
    by_cases e:b=a
    · rw [if_pos e];omega
    have z:=odd a (sub.subset ha) b (sub.subset hb) (Ne.symm e)
    simp only [shape,(side _ ha).2.2,(side _ hb).2.2] at z
    have t:∀ p q:Bool,even (true,p,true,q)=false → 1≤(!q).toNat+(!p).toNat:=by decide +kernel
    rw [if_neg e];exact t _ _ z
  have n(a:Axis)(ha:a∈S):S.length≤total S (c a)+total S (fun b=>c b a)+1:=by
    have t:=totalLe S _ _ (cov a ha)
    simpa only [const,Nat.mul_one,add,pick S (sub.nodup (HN k)),if_pos ha] using t
  have t:=totalLe S _ _ n
  rw [const,add,add,const,Nat.mul_one,swapTotals S S (fun a b=>c b a)] at t
  change S.length*S.length≤total S (fun a=>total S (c a))+total S (fun a=>total S (c a))+S.length at t
  have row(a:Axis)(_:a∈S):total S (c a)+bad E x i a+bad E x m a+degH E k (step x a)≤7:=by
    let w:=fun b=>if b=i ∨ b=m then 0 else c a b
    have l:=sublist w sub
    have g:total S w=total S (c a):=by
      apply totalCong;intro b hb;simp [w,(side b hb).1,(side b hb).2.1]
    have h(b:Axis):w b+(if b=i then c a b else 0)+(if b=m then c a b else 0)=c a b:=by
      by_cases e:b=i <;>by_cases z:b=m <;>simp_all [w]
    have v:=totalCong (H k) _ _ (fun b _=>h b)
    simp only [add,pick (H k) (HN k),if_pos (HM.mpr ik),if_pos (HM.mpr mk)] at v
    change total (H k) w+bad E x i a+bad E x m a=lack E k (step x a) at v
    have q:=missing E k (step x a)
    omega
  have w:=totalLe S _ _ row
  simp only [add,const] at w
  omega
end Field76

end

-- phase76/next/Sectors76.lean
section
namespace Sectors76
open Core75 Fold75 Degree75 Sites75 Bound75 Field76
set_option maxHeartbeats 800000
set_option maxRecDepth 6000

def wt (x:Nat):=total axes (fun i=>(x.testBit i.val).toNat)
def label (x:Nat):Bool:=decide (wt x%2=1)
def shore (k:Axis)(s:Bool):=V.filter (fun x=>x.testBit k.val==s)
def part (k:Axis)(s b:Bool):=(shore k s).filter (fun x=>label x==b)

theorem bit (x:Nat) (i:Axis):(step x i).testBit i.val= !(x.testBit i.val):=by
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow]
theorem side (x:Nat) (i d:Axis) (ne:i≠d):(step x i).testBit d.val=x.testBit d.val:=by
  have e:i.val≠d.val:=fun z=>ne (Fin.ext z)
  simp [step,Nat.testBit_xor,Nat.testBit_two_pow,e]
theorem other (x:Nat)(i:Axis):label (step x i)=(!label x):=by
  let f:=fun x (a:Axis)=>(Nat.testBit x a.val).toNat
  have g(y:Nat):skip (f y) i+f y i=wt y:=off _ _
  have t:=g x;have v:=g (step x i)
  have h:skip (f (step x i)) i=skip (f x) i:=by
    apply totalCong;intro a _
    by_cases c:a=i
    · simp [c]
    simp [c,f,side x i a (Ne.symm c)]
  rw [h] at v
  have n:f x i+f (step x i) i=1:=by unfold f;rw [bit];cases x.testBit i.val <;>rfl
  unfold label
  by_cases p:wt x%2=1
  · have e:wt (step x i)%2≠1:=by omega
    simp [p,e]
  · have e:wt (step x i)%2=1:=by omega
    simp [p,e]

theorem split (l:List Nat)(p:Nat→Bool)(b:Bool)(f:Nat→Nat):
    total (l.filter (fun x=>p x==b)) f+total (l.filter (fun x=>p x==(!b))) f=total l f:=by
  rw [filtered,filtered,←add];apply totalCong;intro x _;dsimp only
  cases p x <;>cases b <;>simp
theorem splitShore (k:Axis)(s:Bool)(f:Nat→Nat):
    total (shore k s) f+total (shore k (!s)) f=total V f:=split _ _ _ _
theorem splitPart (k:Axis)(s b:Bool)(f:Nat→Nat):
    total (part k s b) f+total (part k s (!b)) f=total (shore k s) f:=split _ _ _ _
theorem partV {k:Axis}{s b:Bool}{x:Nat}(h:x∈part k s b):x∈V:=
  (List.mem_filter.mp (List.mem_filter.mp h).1).1

theorem exchange (k:Axis)(s:Bool)(f:Nat→Nat):
    total (shore k s) (fun x=>f (step x k))=total (shore k (!s)) f:=by
  unfold shore;rw [filtered,filtered,←repeatSum (fun x=>if x.testBit k.val==(!s) then f x else 0) k]
  apply totalCong;intro x _;simp only [bit]
  cases s <;>cases x.testBit k.val <;>rfl
theorem turn (k a:Axis)(s b:Bool)(ak:a≠k)(f:Nat→Nat):
    total (part k s b) (fun x=>f (step x a))=total (part k s (!b)) f:=by
  unfold part shore;rw [filtered,filtered,filtered,filtered,
    ←repeatSum (fun x=>if x.testBit k.val==s then (if label x==(!b) then f x else 0) else 0) a]
  apply totalCong;intro x _;simp only [side x a k ak,other]
  cases b <;>cases label x <;>rfl

theorem length (k:Axis)(s b:Bool):(part k s b).length=64:=by
  have h:=splitShore k s (fun _=>1)
  have t:=exchange k s (fun _=>1)
  have q:=splitPart k s b (fun _=>1)
  have ex:∀k:Axis,∃a:Axis,a≠k:=by
    intro i;by_cases q:i=0
    · subst i;exact ⟨1,by decide⟩
    · exact ⟨0,Ne.symm q⟩
  obtain ⟨a,ak⟩:=ex k
  have m:=turn k a s b ak (fun _=>1)
  simp only [const,vLen] at h t q m
  omega

def matchN (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun a=>equal (E x k) (E x a))
def squares (E:Lab)(k:Axis)(x:Nat):=degH E k x*degH E k x+lack E k x*lack E k x
theorem tally (E:Lab)(k:Axis)(x:Nat):
    4*charge (atV E x)+6*atV E x+3=squares E k x+2*matchN E k x:=by
  have h:=HV E k x
  have n:=missing E k x
  have c:matchN E k x=if E x k then degH E k x else lack E k x:=by
    cases q:E x k <;>simp [matchN,q,degH,lack,equal]
  have iden:∀ (t:Fin 8)(b:Bool),let d:=t.val+b.toNat
      4*charge d+6*d+3=t.val*t.val+(7-t.val)*(7-t.val)+2*(if b then t.val else 7-t.val):=by decide +kernel
  have u:=iden ⟨degH E k x,by omega⟩ (E x k)
  rw [c,←h];unfold squares
  rw [show lack E k x=7-degH E k x by omega]
  exact u

theorem transfer (k:Axis)(s b:Bool)(f:Nat→Axis→Nat):
    total (part k s b) (fun x=>total (H k) (fun i=>f (step x i) i))=
    total (part k s (!b)) (fun x=>total (H k) (f x)):=by
  rw [swapTotals (part k s b),swapTotals (part k s (!b))]
  apply totalCong;intro i hi
  exact turn k i s b (HM.mp hi) (fun x=>f x i)

theorem permDegree (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (degH E k)=total (part k s (!b)) (degH E k):=by
  have q:=transfer k s b (fun x i=>(E x i).toNat)
  unfold steady at st; simp only [st] at q
  exact q

def OddAll (E:Lab)(k:Axis):=∀x∈V,Odd E k x
theorem squareSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E)(o:OddAll E k):
    total (part k s b) (squares E k)=1792:=by
  have point(x:Nat):total (H k) (fun a=>value E k (step x a) a)=squares E k x:=by
    have h(a:Axis):value E k (step x a) a=
        degH E k x*(E x a).toNat+lack E k x*(!E x a).toNat:=by
      simp only [value,st x a,twice]
      cases E x a <;>simp
    simp only [h,add,scale]
    rfl
  have q:=transfer k s b (value E k)
  have v:=totalCong (part k s (!b)) _ _ (fun x hx=>field E k x st (o x (partV hx)))
  rw [v,const,length] at q
  simp only [point] at q
  exact q

theorem matchSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (matchN E k)+
    total (part k s (!b)) (matchN (fold E k) k)=448:=by
  let F:=fold E k
  let c:=fun x a=>equal (F x k) (F x a)
  have z:=transfer k s b c
  change _=total (part k s (!b)) (matchN F k) at z
  change _+total (part k s (!b)) (matchN F k)=448
  rw [←z,←add]
  have w(x:Nat):matchN E k x+total (H k) (fun i=>c (step x i) i)=7:=by
    unfold matchN
    rw [←add]
    have p(a:Axis)(ha:a∈H k):equal (E x k) (E x a)+c (step x a) a=1:=by
      have h:=stay E st k x a
      change F (step x a) a=F x a at h
      unfold c;rw [h]
      simp only [F,fold,if_neg (HM.mp ha),↓reduceIte]
      cases E x k <;>cases E x a <;>cases E (step x a) k <;>rfl
    rw [totalCong _ _ _ p,const,HL]
  simp only [w,const,length]

def sectorQ (E:Lab)(k:Axis)(s b:Bool):=total (part k s b) (fun x=>charge (atV E x))
def shoreQ (E:Lab)(k:Axis)(s:Bool):=total (shore k s) (fun x=>charge (atV E x))
def horiz (E:Lab)(k:Axis)(s:Bool):=total (part k s false) (degH E k)
def joins (E:Lab)(k:Axis)(s:Bool):=total (shore k s) (fun x=>(E x k).toNat)
theorem size (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (degH E k)=horiz E k s:=by
  cases b
  · rfl
  · exact permDegree E k s true st

theorem degreeSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E):
    total (part k s b) (atV E)+total (part k s (!b)) (atV (fold E k))=
     horiz E k s+horiz (fold E k) k s+joins E k s:=by
  have h(F:Lab)(j:Bool)(t:steady F):total (part k s j) (atV F)=
     horiz F k s+total (part k s j) (fun x=>(F x k).toNat):=by
    have p:=totalCong (part k s j) _ _ (fun x _=>HV F k x)
    rw [add,size _ _ _ _ t] at p
    exact p.symm
  rw [h E b st,h (fold E k) (!b) (stay E st k)]
  have f(x:Nat):fold E k x k=E x k:=by simp [fold]
  simp only [f,joins]
  rw [←splitPart k s b]
  omega

theorem chargeSum (E:Lab)(k:Axis)(s b:Bool)(st:steady E)(o:OddAll E k):
    4*sectorQ E k s b+6*total (part k s b) (atV E)+192=
      1792+2*total (part k s b) (matchN E k):=by
  have p:=totalCong (part k s b) _ _ (fun x _=>tally E k x)
  simp only [add,scale,const,length,squareSum _ _ _ _ st o] at p
  exact p

theorem identity (r:Graph)(k:Axis)(o:oddShores r k)(s b:Bool):
    let E:=on r
    let F:=fold E k
    2*(sectorQ E k s b+sectorQ F k s (!b))+3*(horiz E k s+horiz F k s+joins E k s)=2048:=by
  have od:OddAll (on r) k:=by
    intro x hx a ha b hb ne;exact o x (List.mem_range.mp hx) a b ne (HM.mp ha) (HM.mp hb)
  have fd:OddAll (fold (on r) k) k:=by
    intro x hx a ha b hb ne
    exact (parity (on r) k a b (HM.mp ha) (HM.mp hb) x).trans (od x hx a ha b hb ne)
  have a:=chargeSum (on r) k s b (same r) od
  have c:=chargeSum (fold (on r) k) k s (!b) (stay _ (same r) k) fd
  have n:=matchSum (on r) k s b (same r)
  have d:=degreeSum (on r) k s b (same r)
  dsimp only;omega

theorem bounds (r:Graph)(k:Axis)(o:oddShores r k)(s b:Bool):
    let E:=on r
    let F:=fold E k
    let w:=sectorQ E k s b+sectorQ F k s (!b)
    let q:=shoreQ E k s+shoreQ F k s
    w%3=1 ∧ 1≤w ∧ 2*w=q ∧ q%6=2 ∧ 2≤q:=by
  have a:=identity r k o s b
  have c:=identity r k o s (!b)
  dsimp only at a c ⊢
  rw [Bool.not_not] at c
  have both(E:Lab):sectorQ E k s b+sectorQ E k s (!b)=shoreQ E k s:=
    splitPart _ _ _ _
  have t:=both (on r);have u:=both (fold (on r) k)
  omega

theorem entire (r:Graph)(k:Axis)(o:oddShores r k):
    let n:=Q (on r)+Q (fold (on r) k)
    n%6=4 ∧ 4≤n:=by
  have a:=bounds r k o true true
  have b:=bounds r k o false true
  have both(E:Lab):shoreQ E k true+shoreQ E k false=Q E:=splitShore _ true _
  have t:=both (on r);have u:=both (fold (on r) k)
  dsimp only at a b ⊢
  omega
end Sectors76

end

-- phase77/five/Flat77.lean
section

namespace Payers77.Instance
open Core75 Fold75 Degree75 Budget76 Edge76 Repair75
set_option maxHeartbeats 900000
set_option maxRecDepth 5400

theorem price0 (p:Instance)(q:Q p.E=0)(hx:x∈V):5≤atV p.E x:=by
  have a:=Sites75.one V List.nodup_range x hx (fun v=>charge (atV p.E v))
  change _≤Q p.E at a
  have l:∀d:Fin 5,0<charge d.val:=by decide +kernel
  by_cases h:atV p.E x<5
  · have t:0<charge (atV p.E x):=l ⟨_,h⟩
    omega
  · omega

theorem demand (p:Instance)(q:Q p.E=0)(c:p.cut x i):4+p.nils x i≤p.arms x i+p.cross x i:=by
  have s:=p.sumDeg c
  have a:=p.price0 q c.1
  have b:=p.price0 q (small _ i c.1)
  omega

theorem located (p:Instance)(w:p.W=0)(c:p.cut x i)(v:p.E (step x i) p.k=false)
    (u:p.paid x i e):∃d, Geometry76.pays p.r p.k x i d e ∧ e=p.payer x i d:=by
  have t:=p.zeroBuy w (p.buyPaid c u)
  obtain ⟨d,m,k⟩:=u
  refine ⟨d,⟨m.2.1,m.1,m.2.2.1,m.2.2.2,p.forces c m,?_⟩,k⟩
  have l:=p.aimed x i d;rw [←k] at l
  rcases l with a|a|a
  · exact .inl a
  · rw [a,tt] at t
    change (p.E (step x i) p.k && _)=true at t
    simp [v] at t
  · exact .inr a

theorem tipU (p:Instance)(w:p.W=0)(c:p.cut x i):
    ∃y,p.cut y i ∧ slot y i=slot x i ∧ p.E (step y i) p.k=false:=by
  cases t:p.E (step x i) p.k
  · exact ⟨x,c,rfl,t⟩
  have q:=p.smallCross w c
  have u:p.E x p.k=false:=by cases u:p.E x p.k <;>simp_all [cross]
  exact ⟨_,p.reverse c,ends _ _,by rw [twice,u]⟩

theorem axisUU (p:Instance)(w:p.W=0)(c:p.cut x i)(v:p.E (step x i) p.k=false)
    (z:p.E x p.k=false)(u:p.paid x i e):e.1=i:=by
  obtain ⟨_,q,_⟩:=p.located w c v u
  have a:=p.zeroBuy w (p.buyPaid c u)
  rcases q.2.2.2.2.2 with f|f
  · rw [f,tt] at a
    change (p.E x p.k && _)=true at a
    simp [z] at a
  · rw [f];rfl

theorem crossOne (p:Instance)(w:p.W=0)(q:Q p.E=0)(c:p.cut x i):p.cross x i=1:=by
  have z:=p.smallCross w c
  by_cases h:p.cross x i=0
  case neg=>omega
  have u:p.E x p.k=false ∧ p.E (step x i) p.k=false:=by
    cases a:p.E x p.k <;>cases b:p.E (step x i) p.k <;>simp_all [cross]
  obtain ⟨y,j,cy,ny,_⟩:=p.third c c
  obtain ⟨z,d,e,uz⟩:=p.tipU w cy
  have ne:slot x i≠slot z j:=by rwa [e]
  have t:=p.demand q c
  have s:=p.demand q d
  have b:=p.smallCross w d
  have a:=p.limit
  obtain ⟨A,B,ab,a₁,a₂,b₁,b₂⟩:=p.couple c d (by omega)
  obtain ⟨a,h₁,h₂⟩:=p.located w c u.2 a₁
  obtain ⟨b,k₁,k₂⟩:=p.located w d uz a₂
  obtain ⟨f,l₁,l₂⟩:=p.located w c u.2 b₁
  obtain ⟨g,m₁,m₂⟩:=p.located w d uz b₂
  have af:a≠f:=by intro v;rw [v] at h₂;exact ab (h₂.trans l₂.symm)
  by_cases parallel:j=i
  · subst j
    have xz:x≠z:=by intro v;exact ne (by rw [v])
    have xp:x≠step z i:=by intro v;exact ne (by rw [v,ends])
    exact (Geometry76.parallel (List.mem_range.mp c.1) xz xp d.2.2.2 p.odd af h₁ k₁ l₁ m₁).elim
  have hA:=p.axisUU w c u.2 u.1 a₁
  have hB:=p.axisUU w c u.2 u.1 b₁
  have f (a:Key)(o:Axis)(ha:a.1=i)(t:Geometry76.pays p.r p.k z j o a):a=slot z i:=by
    rcases t.2.2.2.2.2 with u|u
    · rw [u] at ha;change o=i at ha;rw [u,ha]
    · rw [u] at ha;exact (parallel ha).elim
  exact (ab ((f _ _ hA k₁).trans (f _ _ hB m₁).symm)).elim

theorem keySide (x:Nat)(i k:Axis)(ik:i≠k):(slot x i).2.testBit k.val=x.testBit k.val:=by
  cases t:x.testBit i.val <;>simp [slot,t,Edge76.stay x i k ik]

theorem payerSide (p:Instance)(c:p.cut x i)(q:p.paid x i e):
    e.2.testBit p.k.val=x.testBit p.k.val:=by
  obtain ⟨b,u,v⟩:=q
  have f:=p.aimed x i b;rw [←v]at f
  rcases f with e|e|e
  · rw [e,keySide x _ _ u.2.1]
  · rw [e,keySide _ _ _ u.2.1,Edge76.stay _ _ _ c.2.1]
  · rw [e,keySide _ _ _ c.2.1,Edge76.stay _ _ _ u.2.1]

theorem sameSide (p:Instance)(w:p.W=0)(q:Q p.E=0)(c:p.cut x i)(d:p.cut y j):
    x.testBit p.k.val=y.testBit p.k.val:=by
  have z:=p.smallCross w c
  have t:=p.demand q c
  have s:=p.demand q d
  have b:=p.smallCross w d
  have a:=p.limit
  obtain ⟨_,u,v⟩:=p.common c d (by omega)
  exact (p.payerSide c u).symm.trans (p.payerSide d v)
end Payers77.Instance

end

-- phase77/five/Five77.lean
section

namespace Payers77.Instance
open Core75 Fold75 Degree75 Budget76 Edge76 Repair75 Sectors76
set_option maxHeartbeats 1000000
set_option maxRecDepth 6400

theorem dropArm (p:Instance)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false)
    (hit:p.overlap x i b)(ttP:TT p.r p.k (p.payer x i b)=true):p.F x b=false:=by
  have a:p.E (step x b) p.k=true:=by
    rcases p.aimed x i b with e|e|e <;>rw [e,tt] at ttP
    · exact (Bool.and_eq_true_iff.mp ttP).2
    · have z:p.E (step x i) p.k=true:=(Bool.and_eq_true_iff.mp ttP).1
      rw [u] at z;cases z
    · exact (Bool.and_eq_true_iff.mp ttP).1
  simp [F,fold,hit.2.1,hit.2.2.1,t,a]

theorem drop (p:Instance)(w:p.W=0)(c:p.cut x i)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false):
    atV p.F x + p.arms x i ≤ 7:=by
  have v:p.F x i=false:=by simp [F,fold,t,u,c.2.1,c.2.2.2]
  have pt(b:Axis):(p.F x b).toNat+p.hit x i b+(if b=i then 1 else 0)≤1:=by
    by_cases j:b=i
    · subst b;simp [v,hit,overlap]
    by_cases h:p.overlap x i b
    · have r:=p.dropArm t u h (p.zeroBuy w (p.buys c h))
      simp [j,hit,h,r]
    · simpa [j,hit,h] using Bool.toNat_le (p.F x b)
  have e:=totalLe axes _ _ (fun b _=>pt b)
  simp only [add,const,axLen,pick axes Sites75.nodup,if_pos (Sites75.member _)] at e
  change atV p.F x+p.arms x i+1≤8*1 at e
  omega

theorem fiveLimit (p:Instance)(a:p.a=5):Q p.E=0 ∧ p.W=0 ∧ Q p.F=4:=by
  have v:=p.limit
  have n:4≤Q p.E+Q p.F:=(entire p.r p.k p.odd).2
  omega

theorem flatLimit (p:Instance)(q:Q p.E=0)(t:Q p.F≤4)(s:Bool):shoreQ p.F p.k s=2:=by
  have u(b:Bool):2≤shoreQ p.E p.k b+shoreQ p.F p.k b:=(bounds p.r p.k p.odd b false).2.2.2.2
  have h(L:Lab):shoreQ L p.k s+shoreQ L p.k (!s)=Q L:=splitShore _ _ _
  have l:=h p.E;have f:=h p.F;have d:=u s;have c:=u (!s)
  omega

theorem homeSide (p:Instance)(h:x∈V):x∈shore p.k (x.testBit p.k.val):=by
  exact List.mem_filter.mpr ⟨h,by simp⟩
theorem tip (p:Instance)(w:p.W=0)(q:Q p.E=0)(l:Q p.F≤4)
    (c:p.cut x i)(t:p.E x p.k=true)(u:p.E (step x i) p.k=false):
    p.nils x i=0 ∧ charge (atV p.F x)=1:=by
  have a:=p.flatLimit q l (x.testBit p.k.val)
  have h:=Sites75.one _ (List.filter_sublist.nodup List.nodup_range) x (p.homeSide c.1)
    (fun y=>charge (atV p.F y))
  change charge (atV p.F x)≤shoreQ p.F p.k (x.testBit p.k.val) at h
  have m:=p.demand q c
  have v:=p.smallCross w c
  have n:=p.drop w c t u
  have b:∀d:Fin 5, charge d.val≤2 → d.val=4 ∧ charge d.val=1:=by decide +kernel
  have z:atV p.F x=4 ∧ charge (atV p.F x)=1:=b ⟨atV p.F x,by omega⟩ (show charge (atV p.F x)≤2 by omega)
  omega

theorem unequal (p:Instance)(c:p.cut x i)(d:p.cut y j)(h:p.nils x i=0)
    (k:p.nils y j=0)(n:slot x i≠slot y j):x≠y:=by
  intro t;subst y
  have neq:i≠j:=fun z=>n (by rw [z])
  have v:=p.meetNils c d neq
  omega

theorem tripleBound (l:List Nat)(nd:l.Nodup)(x y z:Nat)(hx:x∈l)(hy:y∈l)(hz:z∈l)
    (xy:x≠y)(xz:x≠z)(yz:y≠z)(f:Nat→Nat):f x+f y+f z≤total l f:=by
  have h:=totalLe l (fun a=>(if a=x then f a else 0)+(if a=y then f a else 0)+
     (if a=z then f a else 0)) f
    (by intro a _;by_cases e:a=x <;>by_cases u:a=y <;>by_cases v:a=z <;>simp_all)
  simpa only [add,pick l nd,if_pos hx,if_pos hy,if_pos hz] using h

theorem flatImpossible (p:Instance)(w:p.W=0)(q:Q p.E=0)(l:Q p.F≤4):False:=by
  obtain ⟨x,i,y,j,c,d,ne⟩:=p.twoCuts
  obtain ⟨z,k,e,nx,ny⟩:=p.third c d
  obtain ⟨u,cu,zu,tu,f₁⟩:=p.orient c (p.crossOne w q c)
  obtain ⟨v,cv,zv,tv,f₂⟩:=p.orient d (p.crossOne w q d)
  obtain ⟨t,ct,zt,tt,f₃⟩:=p.orient e (p.crossOne w q e)
  obtain ⟨a,b⟩:=p.tip w q l cu tu f₁
  obtain ⟨r,s⟩:=p.tip w q l cv tv f₂
  obtain ⟨m,n⟩:=p.tip w q l ct tt f₃
  have uv:=p.unequal cu cv a r (by rwa [zu,zv])
  have ut:=p.unequal cu ct a m (by rwa [zu,zt])
  have vt:=p.unequal cv ct r m (by rwa [zv,zt])
  let f:=u.testBit p.k.val
  have hw:u∈shore p.k f:=p.homeSide cu.1
  have hv:v∈shore p.k f:=by unfold f;rw [p.sameSide w q cu cv];exact p.homeSide cv.1
  have ht:t∈shore p.k f:=by unfold f;rw [p.sameSide w q cu ct];exact p.homeSide ct.1
  have g:=tripleBound (shore p.k f) (List.filter_sublist.nodup List.nodup_range) u v t hw hv ht
    uv ut vt (fun x=>charge (atV p.F x))
  change charge (atV p.F u)+charge (atV p.F v)+charge (atV p.F t)≤shoreQ p.F p.k f at g
  have h:=p.flatLimit q l f
  omega

theorem fourAdds (p:Instance):p.a≤4:=by
  have h:=p.limit
  by_cases t:p.a=5
  · obtain ⟨q,w,v⟩:=p.fiveLimit t
    exact (p.flatImpossible w q (by omega)).elim
  · omega
end Payers77.Instance

namespace Five77
open Core75 Repair75 Bound75
theorem fourAdditions (g r:Graph)(sq:free g)(big:683≤edgeCount g)(k:Axis)
    (keep:agrees g r k)(odd:oddShores r k)(three:delta r g=3):delta g r≤4:=by
  let p:Payers77.Instance:=⟨g,r,k,sq,big,keep,odd,three⟩
  exact p.fourAdds
end Five77

end

-- phase77/five/Spread77.lean
section
namespace Spread77
open Core75 Degree75 Bound75 Repair75 Payers77
set_option maxHeartbeats 1000000

def rot (b : Nat) := b % 4
def sig (b : Fin 16) (i : Nat) := b.val.testBit (rot i)
def tally (s : Nat → Bool) := (s 0).toNat + (s 1).toNat + (s 2).toNat + (s 3).toNat
def removed (g r : Fin 16) (i : Nat) := sig g i && !sig r i
def flips (g r : Fin 16) := tally (fun i => sig g i ^^ sig r i)
def blockers (g r : Fin 16) := tally (fun i => removed g r i && sig r (i+1) && sig r (i+3))
def nils (g r : Fin 16) := tally (fun i => removed g r i && !sig r (i+1) && !sig r (i+3))
def meet (g r : Fin 16) := tally (fun i => removed g r i && removed g r (i+1))
def defect (g : Fin 16) := 1 - tally (sig g) % 2

theorem square : ∀g r : Fin 16, tally (sig g) ≤ 3 → defect r = 0 →
    defect g + 2*blockers g r + 2*meet g r ≤ flips g r + 2*nils g r := by
  decide +kernel

theorem vertex : ∀m d : Fin 9,
    5*m.val ≤ m.val*d.val + charge d.val + m.val*(m.val-1)/2 := by
  decide +kernel

-- B: blockers, N: nils, C: meetings, S: sum of repaired degrees with
-- removal incidence multiplicities, J: crossing incidences at removals.
structure Counts (r a w q h : Nat) where
  B : Nat
  N : Nat
  C : Nat
  S : Nat
  J : Nat
  squareSum : h + 2*B + 2*C ≤ 6*(r+a) + 2*N
  vertexSum : 10*r ≤ S + q + C
  edgeSum : S + N = 6*r + B + J
  crossings : J ≤ r+w

theorem horizontal {r a w q h : Nat} (v : Counts r a w q h) :
    h ≤ 6*a + 2*w + 2*q := by
  have b:=v.squareSum
  have c:=v.vertexSum
  have d:=v.edgeSum
  have e:=v.crossings
  omega

theorem small (p : Instance) (h : Nat) (v : Counts 3 p.a p.W (Q p.E) h) :
    h ≤ 28 ∧ 3+p.a ≤ 7 := by
  have a:=p.fourAdds
  have b:=p.limit
  have c:4≤Q p.E+Q p.F:=(Sectors76.entire p.r p.k p.odd).2
  have d:=horizontal v
  omega

theorem noThree (x y z : Instance) (D a b c I : Nat) (lower : 53 ≤ D)
    (hx : Counts 3 x.a x.W (Q x.E) a)
    (hy : Counts 3 y.a y.W (Q y.E) b)
    (hz : Counts 3 z.a z.W (Q z.E) c)
    (incidence : 2*D ≤ a+b+c+I)
    (internal : I ≤ (3+x.a)+(3+y.a)+(3+z.a)) : False := by
  have u:=small x a hx
  have v:=small y b hy
  have w:=small z c hz
  omega
end Spread77
end

-- phase77/five/Glue77.lean
section
namespace Glue77
open Payers77
set_option maxHeartbeats 1000000

-- Smallest total size of a cut for 0, 1, 2, 3 minority sites on disjoint Q6.
def profile (l : Nat) := if l=0 then 0 else if l=1 then 6 else if l=2 then 10 else if l=3 then 14 else 15
theorem sumProfile (a b : Nat) : profile (a+b) ≤ profile a + profile b := by
  by_cases sa:a≤3
  · by_cases sb:b≤3
    · have t:∀c d:Fin 4, profile (c.val+d.val) ≤ profile c.val + profile d.val:=by
        decide +kernel
      exact t ⟨a,by omega⟩ ⟨b,by omega⟩
    · have t:profile b=15:=by simp [profile, show b≠0 by omega,show b≠1 by omega,
        show b≠2 by omega,show b≠3 by omega]
      rw [t]
      have u:profile (a+b)=15:=by simp [profile, show a+b≠0 by omega,show a+b≠1 by omega,
        show a+b≠2 by omega,show a+b≠3 by omega]
      omega
  · have t:profile a=15:=by simp [profile, show a≠0 by omega,show a≠1 by omega,
      show a≠2 by omega,show a≠3 by omega]
    have u:profile (a+b)=15:=by simp [profile, show a+b≠0 by omega,show a+b≠1 by omega,
      show a+b≠2 by omega,show a+b≠3 by omega]
    omega

-- Full-odd repair via the same square and vertex sums in eight dimensions.
theorem full (r a D Q B C N S k g : Nat) (big : 683 ≤ g)
    (delta : k+r=g+a) (odd : Q+3*k=2048)
    (squareSum : D+2*B+2*C ≤ 7*(r+a)+2*N)
    (vertexSum : 10*r ≤ S+Q+C) (edgeSum : S+N=7*r+B) :
    D+2 ≤ 7*r+a := by omega

theorem noEven (x y : Instance) (l disc g ordinary dij : Nat)
    (big : 683 ≤ g) (shares : ordinary ≤ 4*133+3)
    (planar : g+dij ≤ ordinary+3*64)
    (cut : profile l ≤ disc) (cap : disc ≤ 6+x.a+y.a)
    (even : 64 ≤ dij+6+x.a+y.a+l) : False := by
  have a:=x.fourAdds
  have b:=y.fourAdds
  unfold profile at cut
  repeat' first | omega | split at cut

-- Drop the higher weighted cost on the six shared directions.
structure Weight (A l disc r a D : Nat) where
  commonR : Nat
  commonA : Nat
  dropped : Nat
  isop : profile l ≤ disc
  common : disc ≤ commonR + commonA
  rc : commonR ≤ 6
  ac : commonA ≤ A
  expensive : 7*commonR+commonA ≤ 2*dropped
  repair : 7*r+a+dropped ≤ 42 + A + 7*l
  bound : D+2 ≤ 7*r+a

theorem maximum (A l disc r a D : Nat) (p : Weight A l disc r a D) (small : A ≤ 8) :
    D ≤ 44+A := by
  obtain ⟨u,v,t,i,c,f,g,h,j,k⟩:=p
  unfold profile at i
  repeat' first | omega | split at i

theorem noPair (x y : Instance) (l disc r a D : Nat) (p : Weight (x.a+y.a) l disc r a D)
    (lo : 53 ≤ D) : False := by
  have u:=x.fourAdds
  have v:=y.fourAdds
  have w:=maximum _ _ _ _ _ _ p (by omega)
  omega

-- Alternatively drop the higher number of edits on the shared directions.
theorem noPairDistance (x y : Instance) (l disc r a dropped : Nat)
    (cut : profile l ≤ disc) (cap : disc ≤ 6+x.a+y.a)
    (large : disc ≤ 2*dropped)
    (stitch : r+a+dropped ≤ 6+x.a+y.a+l)
    (removed : r ≤ 6+l) (odd : a+1 ≤ r) (distance : 13 ≤ r+a) : False := by
  have u:=x.fourAdds
  have v:=y.fourAdds
  unfold profile at cut
  repeat' first | omega | split at cut
end Glue77
end

-- phase78/glue/Shared78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
def common (i j : Axis) := axes.filter fun a => a≠i ∧ a≠j
def part (L : List Axis) (E : Lab) :=
  total L (fun a => total (Edge76.lower a) (fun x => (E x a).toNat))
def diff (g h : Graph) : Lab := fun x a => on g x a ^^ on h x a
def slope (f : Nat → Bool) : Lab := fun x a => f x ^^ f (step x a)
def volume (f : Nat → Bool) := total V (fun x => (f x).toNat)
def potential (i j : Axis) (E : Lab) (f : Nat → Bool) :=
  ∀ x∈V, ∀a∈common i j, E x a = slope f x a
def allOdd (h : Graph) := ∀x∈V, ∀a b : Axis, a≠b → even (shape (on h) a b x)=false
def distance (g h : Graph) := delta g h + delta h g
def Shrink := ∀ (i j : Axis), i≠j → ∀ f : Nat → Bool,
  part (common i j) (slope f) ≤ 14 →
  ∃ t, potential i j (slope f) t ∧ Glue77.profile (volume t) ≤ part (common i j) (slope f)
def NoEven := ∀ (g r h : Graph) (i j : Axis), i≠j → free g → 683≤edgeCount g →
  oddShores r i → delta r g=3 → distance g h ≤ 17 →
  (∀x∈V, even (shape (on h) i j x)=true) → False
def FullLimit := ∀h:Graph, allOdd h → edgeCount h≤682
end Shared78
end

-- phase78/glue/Integrate78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxHeartbeats 900000

@[simp] theorem memCommon (i j a : Axis) : a∈common i j ↔ a≠i ∧ a≠j := by
  simp [common,Sites75.member]

def extend (E : Lab) (f : Nat → Bool) (a : Axis) (x : Nat) :=
  if x.testBit a.val then f (step x a) ^^ E x a else f x

theorem along (E : Lab) (st : steady E) (f : Nat → Bool) (a : Axis) (x : Nat) :
    E x a = slope (extend E f a) x a := by
  simp only [slope,extend,Edge76.bit,twice,st x a]
  cases x.testBit a.val <;> cases f x <;> cases f (step x a) <;> cases E x a <;> rfl

theorem across (E : Lab) (f : Nat → Bool) (a b : Axis) (x : Nat) (ne:a≠b)
    (flat:even (shape E a b x)=true)
    (base:E x b=slope f x b) (up:E (step x a) b=slope f (step x a) b) :
    E x b=slope (extend E f a) x b := by
  have h:∀n m u v w z : Bool,
    even (u,v,w,z)=true → z=(n ^^ m) → w=((n ^^ u) ^^ (m ^^ v)):=by decide +kernel
  simp only [slope,extend,Edge76.stay x b a (Ne.symm ne),commute x b a]
  cases x.testBit a.val
  · exact base
  · exact h _ _ _ _ _ _ flat up

def closed (E : Lab) (L : List Axis) :=
  ∀x∈V, ∀a∈L, ∀b∈L, a≠b → even (shape E a b x)=true

theorem integrate (E : Lab) (st:steady E) (L:List Axis) (f:closed E L) :
    ∃t,∀x∈V,∀a∈L,E x a=slope t x a:=by
  induction L with
  | nil=>exact ⟨fun _ => false, by simp⟩
  | cons a L ih=>
    obtain ⟨t,h⟩:=ih (by
      intro x hx c hc b hb cb
      exact f x hx c (by simp [hc]) b (by simp [hb]) cb)
    refine ⟨extend E t a,?_⟩
    intro x hx b hb
    by_cases eq:a=b
    · subst b; exact along E st t a x
    have v:b∈L:=by simpa [Ne.symm eq] using hb
    exact across E t a b x eq (f x hx a (by simp) b hb eq)
      (h x hx b v) (h _ (small x a hx) b v)

theorem discrepancy (r s:Graph) (i j:Axis) (u:oddShores r i) (v:oddShores s j) :
    ∃t,potential i j (diff r s) t:=by
  apply integrate
  · intro x a; simp [diff,same]
  intro x hx a ha b hb ne
  simp only [memCommon] at ha hb
  have t:∀a b c d w x y z:Bool,even (a,b,c,d)=false → even (w,x,y,z)=false →
      even (a ^^ w,b ^^ x,c ^^ y,d ^^ z)=true:=by decide +kernel
  exact t _ _ _ _ _ _ _ _ (u x (List.mem_range.mp hx) a b ne ha.1 hb.1) (v x (List.mem_range.mp hx) a b ne ha.2 hb.2)
end Shared78
end

-- phase78/glue/Uniform78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxRecDepth 6800
set_option maxHeartbeats 1300000

theorem sym (h:Graph)(a b:Axis)(x:Nat):
    even (shape (on h) a b x)=even (shape (on h) b a x):=by
  have w:∀p q r s:Bool,even (p,q,r,s)=even (r,s,p,q):=by decide +kernel
  exact w _ _ _ _
theorem alongPlane (h:Graph)(a b:Axis)(x:Nat):
    even (shape (on h) a b (step x a))=even (shape (on h) a b x):=by
  have w:∀p q r s:Bool,even (p,q,r,s)=even (p,q,s,r):=by decide +kernel
  simp only [shape,same,twice,commute x a b]
  exact w _ _ _ _

theorem sides (h:Graph)(i j:Axis)(ne:i≠j)(u:oddShores h i)(v:oddShores h j)
    (x:Nat)(hx:x∈V)(k:Axis):
    even (shape (on h) i j (step x k))=even (shape (on h) i j x):=by
  by_cases a:k=i
  · subst k;exact alongPlane _ _ _ _
  by_cases b:k=j
  · subst k;rw [sym,alongPlane,sym]
  have t:∀p q r s:Bool,even (p,q,r,s)=false → q= (!(p ^^ r ^^ s)):=by decide +kernel
  have s (z:Nat)(hz:z∈V)(l m:Axis)(lk:l≠k)(lm:l≠m)(km:k≠m)(o:oddShores h m):
      on h (step z k) l= (!(on h z l ^^ on h z k ^^ on h (step z l) k)) :=
    t _ _ _ _ (o _ (List.mem_range.mp hz) _ _ lk lm km)
  have c(z:Nat)(hz:z∈V):=s z hz i j (Ne.symm a) ne b v
  have d(z:Nat)(hz:z∈V):=s z hz j i (Ne.symm b) (Ne.symm ne) a u
  simp only [shape, commute x k j,commute x k i,c x hx,c _ (small x j hx),
    d x hx,d _ (small x i hx),commute x j i]
  have w:∀p q r s a b c d:Bool,
    even (!(p ^^ a ^^ b),!(q ^^ c ^^ d),!(r ^^ a ^^ c),!(s ^^ b ^^ d))=
    even (p,q,r,s):=by decide +kernel
  exact w _ _ _ _ _ _ _ _

theorem descent : ∀x:Fin 256, x.val=0 ∨ ∃i:Axis,step x.val i<x.val:=by
  have p:∀x:Fin 256,x.val=0 ∨ axes.any (fun i=>step x.val i<x.val)=true:=by decide +kernel
  intro x
  rcases p x with z|d
  · exact .inl z
  obtain ⟨i,_,h⟩:= List.any_eq_true.mp d
  exact .inr ⟨i,of_decide_eq_true h⟩

theorem constantOn (f:Nat→Bool)(st:∀x∈V,∀i:Axis,f (step x i)=f x)
    (x:Nat)(hx:x∈V):f x=f 0:=by
  induction x using Nat.strongRecOn with
  | ind n ih =>
    rcases descent ⟨n,List.mem_range.mp hx⟩ with e|⟨i,v⟩
    · change n=0 at e;subst n;rfl
    · exact (st _ hx i).symm.trans (ih _ v (small _ i hx))

theorem uniform (h:Graph)(i j:Axis)(ij:i≠j)(u:oddShores h i)(v:oddShores h j):
    allOdd h ∨ (∀x∈V,even (shape (on h) i j x)=true):=by
  have t:=constantOn (fun x=>even (shape (on h) i j x)) (sides h i j ij u v)
  cases w:even (shape (on h) i j 0)
  · left;intro x hx a b ab
    have l:=List.mem_range.mp hx
    have z:= (t x hx).trans w
    by_cases e:a=i
    · subst a
      by_cases f:b=j
      · subst b;exact z
      · exact v x l i b ab ij f
    by_cases f:b=i
    · subst b
      by_cases g:a=j
      · subst a;rw [sym];exact z
      · exact v x l a i ab g ij
    exact u x l a b ab e f
  · exact .inr (fun x hx=>(t x hx).trans w)
end Shared78
end

-- phase78/glue/Stitch78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxRecDepth 5600
set_option maxHeartbeats 1000000

def joined (r s : Graph)(j : Axis)(f : Nat → Bool) : Lab := fun x a =>
  if a=j then on r x a ^^ slope f x a else on s x a
def stitch (r s : Graph)(j : Axis)(f : Nat → Bool) : Graph :=fun n=>
  joined r s j f (n/8) ⟨n%8,by omega⟩

theorem steadyJoin (r s:Graph)(j:Axis)(f:Nat → Bool) :steady (joined r s j f):=by
  intro x a
  simp only [joined,same,slope,twice,Bool.xor_comm]
theorem stitched (r s:Graph)(j:Axis)(f:Nat → Bool)(x:Nat)(i:Axis) :
    on (stitch r s j f) x i=joined r s j f x i:=by
  have hi:=i.isLt
  have t:addr x i / 8=min x (step x i):=by unfold addr;omega
  have u:(⟨addr x i %8,by omega⟩:Axis)=i:=by apply Fin.ext;unfold addr;dsimp;omega
  change joined r s j f (addr x i /8) ⟨addr x i%8,_⟩=_
  rw [t,u]
  by_cases p:x≤step x i
  · rw [Nat.min_eq_left p]
  · rw [Nat.min_eq_right (by omega)];exact steadyJoin _ _ _ _ _ _

theorem joinedR (r s:Graph)(i j:Axis)(f:Nat → Bool)(z:potential i j (diff r s) f)
    (x:Nat)(hx:x∈V)(a:Axis)(ai:a≠i):
    on (stitch r s j f) x a=(on r x a ^^ slope f x a):=by
  rw [stitched,joined]
  by_cases aj:a=j
  · rw [if_pos aj]
  · rw [if_neg aj,←z x hx a (memCommon i j a|>.mpr ⟨ai,aj⟩)]
    unfold diff
    cases on r x a <;>cases on s x a <;>rfl

theorem shores (r s:Graph)(i j:Axis)(f:Nat → Bool)(z:potential i j (diff r s) f)
    (u:oddShores r i)(v:oddShores s j):
    oddShores (stitch r s j f) i ∧ oddShores (stitch r s j f) j:=by
  constructor
  · intro x h a b ne ai bi
    have hx:x∈V:=List.mem_range.mpr h
    have q:=joinedR r s i j f z
    have p:∀a b c d x y u v:Bool,
      even (a ^^ (x ^^ y),b ^^ (u ^^ v),c ^^ (x ^^ u),d ^^ (y ^^ v))=
      even (a,b,c,d):=by decide +kernel
    simp only [shape,q x hx a ai,q _ (small x b hx) a ai,q x hx b bi,
      q _ (small x a hx) b bi,slope,commute x b a,p]
    exact u x h a b ne ai bi
  · intro x h a b ne aj bj
    simp only [shape,stitched,joined,if_neg aj,if_neg bj]
    exact v x h a b ne aj bj
end Shared78
end

-- phase78/glue/Loss78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxHeartbeats 900000

theorem commC (i j:Axis):common i j=common j i:=by simp [common,and_comm]
theorem eqC (i j:Axis)(E F:Lab)(p:∀x∈V,∀a∈common i j,E x a=F x a):
    part (common i j) E=part (common i j) F:=by
  apply totalCong;intro a ha;apply totalCong;intro x hx;rw [p x (List.mem_filter.mp hx).1 a ha]
theorem leAll (i j:Axis)(E:Lab): part (common i j) E≤part axes E:=by
  unfold part common;rw [filtered];apply totalLe;intro a _
  split <;>omega
theorem distEq (g h:Graph):part axes (diff g h)=distance g h:=by
  unfold part diff distance delta edgeCount
  rw [←add];apply totalCong;intro a _
  rw [←add];apply totalCong;intro x _
  change (_ ^^ _).toNat=(on h x a && !on g x a).toNat+(on g x a && !on h x a).toNat
  cases on g x a <;>cases on h x a <;>rfl

theorem triangle (r s g:Graph)(L:List Axis):
    part L (diff r s) ≤ part L (diff g r)+part L (diff g s):=by
  unfold part diff
  rw [←add];apply totalLe;intro a _
  rw [←add];apply totalLe;intro x _
  cases on r x a <;>cases on s x a <;>cases on g x a <;>decide

theorem slopeLe (f:Nat→Bool)(j:Axis):
    total (Edge76.lower j) (fun x=>(slope f x j).toNat) ≤ volume f:=by
  let p:=fun x:Nat=>if !x.testBit j.val then (slope f x j).toNat else 0
  unfold Edge76.lower;rw [filtered];change total V p≤volume f
  have h(x:Nat):p x+p (step x j)≤(f x).toNat+(f (step x j)).toNat:=by
    simp only [p,Edge76.bit,slope,twice]
    cases x.testBit j.val <;>cases f x <;>cases f (step x j) <;>decide
  have t:=totalLe V _ _ (fun x _=>h x)
  rw [add,add,repeatSum p j,repeatSum (fun x=>(f x).toNat) j] at t
  unfold volume;omega

def cmp (m:Bool→Bool→Bool)(g h:Graph):Lab:=fun x a=>m (on g x a) (on h x a)
theorem loss (m:Bool→Bool→Bool)(g r s:Graph)(i j:Axis)(f:Nat→Bool):
    part axes (cmp m g (stitch r s j f))+part (common i j) (cmp m g r) ≤
    part axes (cmp m g r)+part axes (cmp m g s)+volume f:=by
  let w:=fun p:Graph=>fun a:Axis=>total (Edge76.lower a) (fun x=>(cmp m g p x a).toNat)
  have one (a:Axis)(ne:a≠j):w (stitch r s j f) a=w s a:=by
    unfold w cmp;simp only [stitched,joined,if_neg ne]
  have two:w (stitch r s j f) j≤w r j+volume f:=by
    have point(x:Nat):(cmp m g (stitch r s j f) x j).toNat ≤
        (cmp m g r x j).toNat + (slope f x j).toNat:=by
      simp only [cmp,stitched,joined,↓reduceIte]
      cases slope f x j
      · simp
      · have t:=Bool.toNat_le (m (on g x j) (on r x j ^^ true))
        simp only [Bool.toNat_true];omega
    have t:=totalLe (Edge76.lower j) _ _ (fun x _=>point x)
    rw [add] at t
    have a:=slopeLe f j
    unfold w;omega
  have point(a:Axis):w (stitch r s j f) a+(if decide (a≠i ∧ a≠j) then w r a else 0)
      ≤ w r a+w s a+(if a=j then volume f else 0):=by
    by_cases eq:a=j
    · subst a;simp;omega
    · rw [one a eq];split <;>omega
  have t:=totalLe axes _ _ (fun a _=>point a)
  simp only [add,pick axes Sites75.nodup,if_pos (Sites75.member j)] at t
  unfold part common;rw [filtered];exact t

theorem cost (g r s:Graph)(i j:Axis)(f:Nat→Bool):
    distance g (stitch r s j f)+part (common i j) (diff g r) ≤ distance g r+distance g s+volume f := by
  have w:=loss Bool.xor g r s i j f
  change part axes (diff g _)+part (common i j) (diff g r)≤part axes (diff g r)+part axes (diff g s)+_ at w
  simpa only [distEq] using w

theorem outCost (g r s:Graph)(i j:Axis)(f:Nat→Bool):
    delta (stitch r s j f) g ≤ delta r g+delta s g+volume f := by
  have w:=loss (fun a b=>a && !b) g r s i j f
  change delta (stitch r s j f) g + _ ≤ delta r g+delta s g+volume f at w
  omega
end Shared78
end

-- phase78/glue/Distance78.lean
section
namespace Shared78
open Core75 Fold75 Bound75 Repair75
set_option maxRecDepth 5800
set_option maxHeartbeats 1100000

def Repair3 (g r:Graph)(i:Axis):=agrees g r i ∧ oddShores r i ∧ delta r g=3

theorem oriented (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j)
    (ord:part (common i j) (diff g s) ≤ part (common i j) (diff g r)):
    ∃h,allOdd h ∧ distance g h≤12:=by
  have d₁:distance g r≤7:=by
    have t:=Five77.fourAdditions _ _ sq big i u.1 u.2.1 u.2.2
    unfold distance;rw [u.2.2];omega
  have d₂:distance g s≤7:=by
    have t:=Five77.fourAdditions _ _ sq big j v.1 v.2.1 v.2.2
    unfold distance;rw [v.2.2];omega
  let disc:=part (common i j) (diff r s)
  let dropped:=part (common i j) (diff g r)
  have t:=triangle r s g (common i j)
  have v₁:=leAll i j (diff g r)
  rw [distEq] at v₁
  have v₂:=leAll i j (diff g s)
  rw [distEq] at v₂
  have cap:disc≤14:=by unfold disc;omega
  have bigDrop:disc≤2*dropped:=by unfold dropped disc;omega
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u.2.1 v.2.1
  have c:disc=part (common i j) (slope w):=eqC _ _ _ _ hw
  obtain ⟨f,hf,smallCut⟩:=cut i j ne w (c ▸ cap)
  rw [←c] at smallCut
  have pot:potential i j (diff r s) f:=fun x hx a ha=>(hw _ hx _ ha).trans (hf _ hx _ ha)
  let h:=stitch r s j f
  have b:=cost g r s i j f
  change distance g h+dropped≤_ at b
  have sh:=shores r s i j f pot u.2.1 v.2.1
  have little:volume f=0 ∨ volume f+2≤dropped:=by
    unfold Glue77.profile at smallCut
    repeat' first | omega | split at smallCut
  have D:distance g h≤14:=by omega
  have hO:allOdd h:=by
    rcases uniform h i j ne sh.1 sh.2 with yes|no
    · exact yes
    · exact (evenOff g r h i j ne sq big u.2.1 u.2.2 (by omega) no).elim
  refine ⟨h,hO,?_⟩
  rcases little with zero|pos
  · have R:=outCost g r s i j f
    change delta h g≤_ at R
    rw [u.2.2,v.2.2,zero] at R
    have lim:=oddLimit _ hO
    have e:=difference g h
    unfold distance;omega
  · omega

theorem glued (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j):
    ∃h,allOdd h ∧ distance g h≤12:=by
  by_cases t:part (common i j) (diff g s)≤part (common i j) (diff g r)
  · exact oriented cut evenOff oddLimit g r s sq big i j ne u v t
  · apply oriented cut evenOff oddLimit g s r sq big j i (Ne.symm ne) v u
    rw [commC];omega

theorem uniqueAxis (cut:Shrink)(evenOff:NoEven)(oddLimit:FullLimit)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h → 13≤distance g h)
    (i j:Axis)(u:Repair3 g r i)(v:Repair3 g s j):i=j:=by
  by_cases ne:i=j
  · exact ne
  obtain ⟨h,ho,d⟩:=glued cut evenOff oddLimit g r s sq big i j ne u v
  have t:=prior _ ho
  omega
end Shared78
end

-- phase78/Common78.lean
section
namespace Common78
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000
theorem full :FullLimit:=by
  intro h o
  have sq:free h:=by
    intro x hx a b ab p
    have f:=o x (List.mem_range.mpr hx) a b ab
    simp [even,shape,p.1,p.2.1,p.2.2.1,p.2.2.2] at f
  exact twoOdd h sq 0 (fun x v a b t _ _=>o x (List.mem_range.mpr v) a b t)
theorem size (i j:Axis)(ne:i≠j):(common i j).length=6:=by
  have q:∀a b:Axis,a≠b→(common a b).length=6:=by decide +kernel
  exact q i j ne
theorem split (i j:Axis)(ne:i≠j)(f:Axis→Nat):
    total (common i j) f+f i+f j=total axes f:=by
  have m:=totalCong axes _ _ (fun a _=>show
    (if decide (a≠i ∧ a≠j) then f a else 0)+(if a=i then f a else 0)+(if a=j then f a else 0)=f a by
    by_cases x:a=i <;>by_cases y:a=j <;> simp [x,y,ne,Ne.symm ne])
  unfold common;rw [filtered]
  simp only [add,pick axes Sites75.nodup,if_pos (Sites75.member _)] at m
  exact m
theorem vertex (L:List Axis)(hn:L.length=6)(f:Axis→Bool):
    6*total L (fun a=>(f a).toNat)≤4+total L (fun a=>total L (fun b=>equal (f a) (f b))):=by
  let u:=total L (fun a=>(f a).toNat)
  let n:=total L (fun a=>(!f a).toNat)
  have w:u+n=6:=by
    unfold u n;rw [←add]
    have a(x:Axis):(f x).toNat+(!f x).toNat=1:=by cases f x <;>rfl
    simp [a,const,hn]
  have t (a:Axis):total L (fun b=>equal (f a) (f b))=u*(f a).toNat+n*(!f a).toNat:=by
    cases e:f a
    · simp [n,equal]
    · simp [u,equal]
  simp only [t,add,scale]
  change 6*u≤4+(u*u+n*n)
  have b:∀x:Fin 7,6*x.val≤4+(x.val*x.val+(6-x.val)*(6-x.val)):=by decide +kernel
  rw [show n=6-u by omega]
  exact b ⟨u,by omega⟩
theorem oddPair (g:Graph)(a b:Axis)(o:∀x∈V,even (shape (on g) a b x)=false):
    eqs (on g) a b=128:=by
  have w:∀u v s t:Bool,even (u,v,s,t)=false→corners equal (u,v,s,t)=2:=by decide +kernel
  have d:=around (on g) (same g) a b equal
  have m:census (on g) a b (corners equal)=512:=by
    unfold census
    have p(x:Nat)(v:x∈V):corners equal (shape (on g) a b x)=2:=w _ _ _ _ (o x v)
    rw [totalCong _ _ _ p,const,vLen]
  change _=4*eqs (on g) a b at d
  omega
theorem commonCost (g:Graph)(i j:Axis)(ne:i≠j)(odd:oddShores g i):
    total (common i j) (dir (on g))≤1066:=by
  let L:=common i j
  have z:L.length=6:=size i j ne
  have mem(a:Axis)(q:a∈L):a≠i:=by
    have b:decide (a≠i∧a≠j)=true:=(List.mem_filter.mp q).2
    exact (of_decide_eq_true b).1
  have b(a:Axis)(u:a∈L):total L (eqs (on g) a)=896:=by
    have c(d:Axis)(v:d∈L):eqs (on g) a d=128+(if d=a then 128 else 0):=by
      by_cases t:d=a
      · subst d;simp [eqs,equal,const,vLen]
      rw [if_neg t,Nat.add_zero]
      exact oddPair g a d (fun x hx=>odd x (List.mem_range.mp hx) a d (Ne.symm t) (mem a u) (mem d v))
    have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
    rw [totalCong _ _ _ c, add,const,z,pick L nd a (fun _=>128),if_pos u]
  let f:=fun (x:Nat)(a b:Axis)=>equal (on g x a) (on g x b)
  have r(a:Axis):total V (fun x=>total L (f x a))=total L (eqs (on g) a):=swapTotals _ _ _
  have q:=totalLe V _ _ (fun x _=>vertex L z (on g x))
  simp only [scale,add,const,vLen] at q
  rw [swapTotals V L,swapTotals V L] at q
  change 6*total L (dir (on g))≤256*4+total L (fun a=>total V (fun x=>total L (f x a))) at q
  simp only [r] at q
  rw [totalCong _ _ _ b,const,z] at q
  change total L (dir (on g))≤1066
  omega
end Common78
end

-- phase78/Orbit78.lean
section
namespace Orbit78
open Core75 Degree75 Shared78
set_option maxHeartbeats 650000
set_option maxRecDepth 4800
def walk :List Axis→(Nat→Nat)→Nat→Nat
  | [],w,x=>w x
  | a::l,w,x=>walk l w x+walk l w (step x a)

theorem shift (l:List Axis)(w:Nat→Nat)(x:Nat)(a:Axis):
    walk l (fun y=>w (step y a)) x=walk l w (step x a):=by
  induction l generalizing x with
  | nil=>rfl
  | cons b l ih=>simp only [walk,ih,commute x b a]
theorem invariant (l:List Axis)(w:Nat→Nat)(x:Nat)(a:Axis)(h:a∈l):
    walk l w (step x a)=walk l w x:=by
  induction l generalizing x with
  | nil=>simp at h
  | cons b l ih=>
    rcases List.mem_cons.mp h with e|e
    · subst b;simp only [walk,twice];omega
    simp only [walk,commute x a b,ih _ e]

theorem uniform (l:List Axis)(u x:Nat):walk l (fun _=>u) x=2^l.length*u:=by
  induction l generalizing x with
  | nil=>simp [walk]
  | cons _ _ ih=>simp only [walk,ih,List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul]
theorem mix (l:List Axis)(f g:Nat→Nat)(x:Nat):
    walk l (fun y=>f y+g y) x=walk l f x+walk l g x:=by
  induction l generalizing x with
  | nil=>rfl
  | cons _ _ ih=>simp only [walk,ih];omega
theorem mono (l:List Axis)(f g:Nat→Nat)(bound:∀x,f x≤g x)(x:Nat):walk l f x≤walk l g x:=by
  induction l generalizing x with
  | nil=>exact bound x
  | cons _ _ ih=>exact Nat.add_le_add (ih _) (ih _)
theorem act (l:List Axis)(f g:Nat→Nat)(ok:∀x∈V,f x=g x)(x:Nat)(h:x∈V):walk l f x=walk l g x:=by
  induction l generalizing x with
  | nil=>exact ok x h
  | cons a _ ih=>simp only [walk,ih _ h,ih _ (small x a h)]
theorem times (l:List Axis)(f:Nat→Nat):
    total V (walk l f)=2^l.length*total V f:=by
  induction l with
  | nil=>simp [walk]
  | cons a l ih=>
    change total V (fun x=>walk l f x+walk l f (step x a))=_
    rw [add,repeatSum,ih,List.length_cons,Nat.pow_succ,Nat.mul_right_comm,Nat.mul_two]
theorem commuteSum (l:List Axis)(f:Nat→Nat→Nat)(x:Nat):
    walk l (fun w=>total V (fun y=>f y w)) x=total V (fun y=>walk l (f y) x):=by
  induction l generalizing x with
  | nil=>rfl
  | cons a l ih=>simp only [walk,ih,add]
def item (y u x:Nat):=if x=y then u else 0
theorem gap (l:List Axis)(a:Axis)(h:a∉l)(x y u:Nat)(ne:x.testBit a.val≠y.testBit a.val):
    walk l (item y u) x=0:=by
  induction l generalizing x with
  | nil=>simp [walk,item,show x≠y from fun c=>ne (by rw [c])]
  | cons b l ih=>
    have v:a∉l:=fun e=>h (List.mem_cons_of_mem _ e)
    have t:b≠a:=fun e=>h (by simp [e])
    have m:(step x b).testBit a.val≠y.testBit a.val:=by rw [Edge76.stay x b a t];exact ne
    rw [walk,ih v _ ne,ih v _ m]
theorem once (l:List Axis)(nd:l.Nodup)(x y u:Nat):walk l (item y u) x≤u:=by
  induction l generalizing x with
  | nil=>unfold walk item;split <;>omega
  | cons a l ih=>
    obtain ⟨v,n⟩:=List.nodup_cons.mp nd
    by_cases c:x.testBit a.val=y.testBit a.val
    · have m:(step x a).testBit a.val≠y.testBit a.val:=by rw [Edge76.bit,c];simp
      rw [walk,gap l a v _ _ _ m,Nat.add_zero];exact ih n x
    rw [walk,gap l a v _ _ _ c,Nat.zero_add];exact ih n _
theorem limited (l:List Axis)(nd:l.Nodup)(x:Nat)(h:x∈V)(f:Nat→Nat):walk l f x≤total V f:=by
  have un(y:Nat)(v:y∈V):f y=total V (fun t=>item t (f t) y):=by
    simp only [item,eq_comm (a:=y),pick V List.nodup_range,if_pos v]
  rw [act l _ _ un x h,commuteSum l (fun t=>item t (f t))]
  exact totalLe _ _ _ (fun y _=>once l nd x y _)
end Orbit78
end

-- phase78/Price78.lean
section
namespace Price78
set_option maxRecDepth 11500
set_option maxHeartbeats 5000000
def table : Nat→ List Nat
  | 0=>[0,0]
  | 1=>[0,1,0]
  | 2=>[0,2,2,2,0]
  | 3=>[0,3,4,5,4,5,4,3,0]
  | 4=>[0,4,6,8,8,10,10,10,8,10,10,10,8,8,6,4,0]
  | 5=>[0,5,8,11,12,15,16,17,16,19,20,21,20,21,20,19,16,19,20,21,20,21,20,19,16,17,16,15,12,11,8,5,0]
  | 6=>[0,6,10,14,16,20,22,24,24,28,30,32,32,34,34,34,32,36,38,40,40,42,42,42,40,42,42,42,40,40,38,36,32,36,38,40,40,42,42,42,40,42,42,42,40,40,38,36,32,34,34,34,32,32,30,28,24,24,22,20,16,14,10,6,0]
  | _=>[]
def p (n u:Nat):=(table n)[u]?.getD 0
theorem recurrence (n a b:Nat)(six:n<6)(a0:a≤2^n)(b0:b≤2^n):
    p (n+1) (a+b)≤p n a+p n b+(a-b)+(b-a):=by
  have k:∀d:Fin 6,∀u v:Fin (2^d.val+1),
     p (d.val+1) (u.val+v.val)≤p d.val u.val+p d.val v.val+(u.val-v.val)+(v.val-u.val):=by decide +kernel
  exact k ⟨n,six⟩ ⟨a,Nat.lt_succ_of_le a0⟩ ⟨b,Nat.lt_succ_of_le b0⟩
theorem small (u:Nat)(s:u≤64)(b:p 6 u ≤ 14):
    let v:=min u (64-u)
    14*v≤3*p 6 u ∧ (0<v→6≤p 6 u):=by
  have k:∀x:Fin 65,p 6 x.val≤14 →
     14*min x.val (64-x.val)≤3*p 6 x.val ∧ (0<min x.val (64-x.val)→6≤p 6 x.val):=by decide +kernel
  exact k ⟨u,by omega⟩ b
theorem medium (u:Nat)(s:u≤64)(b:p 6 u ≤ 26):
    3*min u (64-u)≤p 6 u:=by
  have k:∀x:Fin 65,p 6 x.val≤26 → 3*min x.val (64-x.val)≤p 6 x.val:=by decide +kernel
  exact k ⟨u,by omega⟩ b
end Price78
end

-- phase78/Boundary78.lean
section
namespace Boundary78
open Core75 Degree75 Shared78 Orbit78
set_option maxHeartbeats 900000
set_option maxRecDepth 4900
def ct (l:List Axis)(f:Nat→Bool):=walk l (fun y=>(f y).toNat)
def rate (l:List Axis)(f:Nat→Bool)(y:Nat):=total l (fun i=>(slope f y i).toNat)
def bd (l:List Axis)(f:Nat→Bool):=walk l (rate l f)
theorem size (l:List Axis)(f:Nat→Bool)(x:Nat):ct l f x≤2^l.length:=by
  have j:=mono l _ (fun _=>1) (fun y=>show (f y).toNat≤1 by cases f y <;>decide) x
  rw [Orbit78.uniform,Nat.mul_one] at j
  exact j
theorem gap (l:List Axis)(f:Nat→Bool)(i:Axis)(x:Nat):
    ct l f x≤ct l f (step x i)+walk l (fun y=>(slope f y i).toNat) x:=by
  have h(y:Nat):(f y).toNat≤(f (step y i)).toNat+(slope f y i).toNat:=by
    unfold slope;cases f y <;>cases f (step y i) <;>decide
  have t:=mono l _ _ h x
  rw [mix,shift l (fun y=>(f y).toNat)] at t
  exact t
theorem symmetric (l:List Axis)(f:Nat→Bool)(i:Axis)(x:Nat):
    walk l (fun y=>(slope f y i).toNat) (step x i)=walk l (fun y=>(slope f y i).toNat) x:=by
  rw [←shift]
  simp only [slope,twice,Bool.xor_comm]
theorem lower (l:List Axis)(f:Nat→Bool)(n:l.length≤6)(x:Nat):
    2*Price78.p l.length (ct l f x)≤bd l f x:=by
  induction l generalizing x with
  | nil=>cases t:f x <;>simp [bd,ct,walk,t,Price78.p,Price78.table]
  | cons a l ih=>
    rw [List.length_cons] at n
    have h:=ih (by omega) x
    have j:=ih (by omega) (step x a)
    have z:=gap l f a x
    have b:=gap l f a (step x a)
    rw [twice,symmetric] at b
    let e:=fun y=>(slope f y a).toNat
    have eq:rate (a::l) f=(fun y=>e y+rate l f y):=rfl
    have s:bd (a::l) f x=bd l f x+bd l f (step x a)+2*walk l e x:=by
      unfold bd;rw [walk,eq,mix,mix]
      have v:walk l e (step x a)=walk l e x:=symmetric _ _ _ _
      omega
    have p:=Price78.recurrence l.length (ct l f x) (ct l f (step x a)) (by omega) (size _ _ _) (size _ _ _)
    rw [s,List.length_cons]
    change 2*Price78.p (l.length+1) (ct l f x+ct l f (step x a))≤_
    unfold e
    omega

theorem double (l:List Axis)(f:Nat→Bool):total V (rate l f)=2*part l (slope f):=by
  unfold rate part
  rw [swapTotals,←scale]
  apply totalCong;intro i _
  unfold Edge76.lower;rw [filtered]
  let p:=fun x=>if !x.testBit i.val then (slope f x i).toNat else 0
  have q(x:Nat):(slope f x i).toNat=p x+p (step x i):=by
    unfold p
    rw [Edge76.bit]
    cases x.testBit i.val <;>simp [slope,twice,Bool.xor_comm]
  rw [totalCong _ _ _ (fun x _=>q x),add,repeatSum]
  change _=2*total V p
  omega
end Boundary78
end

-- phase78/Shrink78.lean
section
namespace Shrink78
open Core75 Degree75 Shared78 Orbit78 Boundary78
set_option maxHeartbeats 700000
set_option maxRecDepth 4200
def select (l:List Axis)(f:Nat→Bool)(x:Nat):=if ct l f x≤32 then f x else !f x
theorem stable (l:List Axis)(f:Nat→Bool)(a:Axis)(h:a∈l)(x:Nat):
    slope f x a=slope (select l f) x a:=by
  have q:ct l f (step x a)=ct l f x:=invariant l _ x a h
  unfold slope select;rw [q]
  by_cases t:ct l f x≤32
  · simp [t]
  simp only [if_neg t]
  cases f x <;>cases f (step x a) <;>rfl
theorem counted (l:List Axis)(f:Nat→Bool)(n:l.length=6)(x:Nat):
    ct l (select l f) x=min (ct l f x) (64-ct l f x):=by
  have z(k:List Axis)(p:∀a∈k,a∈l)(y:Nat):ct k (select l f) y=
      if ct l f y≤32 then ct k f y else ct k (fun a=> !f a) y:=by
    induction k generalizing y with
    | nil=>
      change (select l f y).toNat=if ct l f y≤32 then (f y).toNat else (!f y).toNat
      unfold select;split <;>rfl
    | cons a k ih=>
      have h:ct l f (step y a)=ct l f y:=invariant l _ _ a (p _ (by simp))
      have w:=ih (fun b hb=>p b (List.mem_cons_of_mem _ hb))
      have r(f':Nat→Bool):ct (a::k) f' y=ct k f' y+ct k f' (step y a):=rfl
      simp only [r,w,h];split <;>rfl
  have j:ct l f x+ct l (fun a=> !f a) x=64:=by
    unfold ct;rw [←mix]
    have t(u:Nat):(f u).toNat+(!f u).toNat=1:=by cases f u <;>rfl
    simp only [t,Orbit78.uniform,n]
  rw [z l (fun _ h=>h) x]
  split <;>omega
theorem aggregate (l:List Axis)(nd:l.Nodup)(six:l.length=6)(f:Nat→Bool)
    (a b:Nat)(c:∀u≤64,Price78.p 6 u≤part l (slope f) → a*min u (64-u)≤b*Price78.p 6 u):
    a*volume (select l f)≤b*part l (slope f):=by
  have bound(x:Nat)(hx:x∈V):2*(a*ct l (select l f) x)≤b*bd l f x:=by
    have z:=Boundary78.lower l f (by omega) x
    have u:=limited l nd x hx (rate l f)
    rw [double] at u
    change bd l f x≤_ at u
    rw [six] at z
    have s:=Boundary78.size l f x
    rw [six]at s
    have q:=c (ct l f x) s (by omega)
    rw [←counted l f six x] at q
    have e:=Nat.mul_le_mul_left b z
    rw [Nat.mul_left_comm b 2] at e
    omega
  have v:=totalLe V _ _ bound
  simp only [scale,ct,bd,times,six,double] at v
  change 2*(a*(64*volume (select l f)))≤b*(64*(2*part l (slope f))) at v
  rw [Nat.mul_left_comm a 64, Nat.mul_left_comm b 64,Nat.mul_left_comm b 2] at v
  omega
theorem general (i j:Axis)(ne:i≠j)(f:Nat→Bool)(q:part (common i j) (slope f)≤26):
    ∃ t,potential i j (slope f) t ∧ Glue77.profile (volume t)≤part (common i j) (slope f) ∧
      (volume t=0 ∨ 2*volume t+4≤part (common i j) (slope f)):=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  refine ⟨select L f,fun x _ a p=>stable L f a p x,?_⟩
  change part L _ ≤26 at q
  change Glue77.profile (volume (select L f))≤part L _ ∧ (volume (select L f)=0 ∨ 2*volume (select L f)+4≤part L _)
  have b:=aggregate L nd n f
  by_cases sm:part L (slope f)≤14
  · have h:=b 14 3 (fun u v e=>(Price78.small u v (by omega)).1)
    by_cases m:part L (slope f)<6
    · have w:=b 1 0 (fun u v e=>by have t:=(Price78.small u v (by omega)).2;omega)
      have t:volume (select L f)=0:=by omega
      simp [t,Glue77.profile]
    unfold Glue77.profile;repeat' first | omega | split
  have h:=b 3 1 (fun u v e=>by have p:=Price78.medium u v (by omega);omega)
  unfold Glue77.profile;repeat' first | omega | split
theorem shrink:Shrink:=by
  intro i j ne f q
  obtain ⟨t,a,b,_⟩:=general i j ne f (by omega)
  exact ⟨t,a,b⟩
end Shrink78
end

-- phase78/Join78.lean
section
namespace Join78
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
set_option maxHeartbeats 950000
set_option maxRecDepth 4900
def mass (u:Shape):=u.1.toNat+u.2.1.toNat+u.2.2.1.toNat+u.2.2.2.toNat
theorem massSum (E:Lab)(i j:Axis):census E i j mass=2*dir E i+2*dir E j:=by
  unfold census mass shape dir
  simp only [add]
  rw [repeatSum (fun x=>(E x i).toNat) j,repeatSum (fun x=>(E x j).toNat) i]
  omega
theorem low (g r:Graph)(i j:Axis)(ne:i≠j)(big:683≤edgeCount g)
    (odd:oddShores r i)(few:delta r g=3):294≤dir (on g) i+dir (on g) j:=by
  have h:=Common78.commonCost r i j ne odd
  have b:=Common78.split i j ne (dir (on g))
  have c:=Common78.split i j ne (dir (on (extras r g)))
  have z(t:Graph):total axes (dir (on t))=2*edgeCount t:=countG _
  rw [z] at b c
  have f(i:Axis):dir (on g) i≤dir (on r) i+dir (on (extras r g)) i:=by
    unfold dir;rw [←add];apply totalLe;intro x _
    rw [Budget76.extra]
    cases on g x i <;>cases on r x i <;>decide
  have m:=totalLe (common i j) _ _ (fun a _=> f a)
  rw [add]at m
  unfold delta at few
  omega
theorem diffCount (g h:Graph):total axes (dir (diff g h))=2*distance g h:=by
  have z(i:Axis):dir (diff g h) i= dir (on (extras g h)) i+dir (on (extras h g)) i:=by
    unfold dir;rw [←add];apply totalCong;intro x _
    simp only [diff,Budget76.extra];cases on g x i <;>cases on h x i <;>rfl
  rw [totalCong _ _ _ (fun a _=>z a),add]
  change totD _+totD _=_
  rw [countG,countG];unfold distance delta;omega
theorem noEven:NoEven:=by
  intro g r h i j ne sq big odd few dist evenH
  have t:=low g r i j ne big odd few
  have key:∀a b c d u v w z:Bool,solid (a,b,c,d)=0 → even (u,v,w,z)=true →
      mass (a,b,c,d)≤2+mass (a^^u,b^^v,c^^w,d^^z):=by decide +kernel
  have p(x:Nat)(hx:x∈V):mass (shape (on g) i j x)≤2+mass (shape (diff g h) i j x):=
      key _ _ _ _ _ _ _ _ (noSolid g sq i j ne x hx) (evenH x hx)
  have u:=totalLe _ _ _ p
  simp only [add,const,vLen]at u
  change census (on g) i j mass≤256*2+census (diff g h) i j mass at u
  rw [massSum,massSum]at u
  have e:=Common78.split i j ne (dir (diff g h))
  rw [diffCount]at e
  omega
end Join78
end

-- phase78/Unique78.lean
section
namespace Unique78
open Shared78 Core75 Fold75 Bound75 Repair75
theorem close (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:Repair3 g r i)(v:Repair3 g s j):
    ∃h,allOdd h ∧ distance g h≤12:=
  glued Shrink78.shrink Join78.noEven Common78.full g r s sq big i j ne u v
theorem unique (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h→13≤distance g h)
    (i j:Axis)(u:Repair3 g r i)(v:Repair3 g s j):i=j:=
  uniqueAxis Shrink78.shrink Join78.noEven Common78.full g r s sq big prior i j u v
end Unique78
end

-- phase78/Fiber78.lean
section
namespace Fiber78
open Core75 Degree75 Fold75 Orbit78
set_option maxHeartbeats 700000
set_option maxRecDepth 3900
def weight (b:Bool)(f:Nat→Nat)(x:Nat):=if Sectors76.label x=b then f x else 0
def sum (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat):=walk l (weight b f) x
theorem addW (l:List Axis)(x:Nat)(b:Bool)(f g:Nat→Nat):
    sum l x b (fun y=>f y+g y)=sum l x b f+sum l x b g:=by
  unfold sum;rw [←mix];congr 1;funext y;unfold weight;split <;>simp
theorem turned (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat)(a:Axis)(ha:a∈l):
    sum l x b (fun y=>f (step y a))=sum l x (!b) f:=by
  unfold sum
  rw [←invariant l (weight (!b) f) x a ha,←shift]
  congr 1;funext y
  unfold weight;rw [Sectors76.other]
  cases Sectors76.label y <;>cases b <;>rfl
theorem whole (l:List Axis)(x:Nat)(f:Nat→Nat):
    sum l x true f+sum l x false f=walk l f x:=by
  unfold sum;rw [←mix];congr 1;funext y;unfold weight;cases Sectors76.label y <;>simp
theorem length (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6):
    sum l x b (fun _=>1)=32:=by
  have ex:∃a,a∈l:=by cases l with
    | nil=>simp at n
    | cons a _=>exact ⟨a,by simp⟩
  obtain ⟨a,ha⟩:=ex
  have s:=turned l x true (fun _=>1) a ha
  have z:=whole l x (fun _=>1)
  rw [uniform,n] at z
  change sum l x true (fun _=>1)=sum l x false (fun _=>1) at s
  cases b <;>omega
theorem factor (l:List Axis)(x:Nat)(b:Bool)(f:Nat→Nat)(m:Nat):
    sum l x b (fun y=>m*f y)=m*sum l x b f:=by
  induction l generalizing x with
  | nil=>simp [sum,weight,walk];split <;>simp
  | cons a l ih=>
    change sum l x b _+sum l (step x a) b _=m*(sum l x b _+sum l (step x a) b _)
    rw [ih,ih,Nat.mul_add]
theorem constant (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6)(m:Nat):
    sum l x b (fun _=>m)=m*32:=by
  simpa only [Nat.mul_one,length _ _ _ n] using factor l x b (fun _=>1) m
theorem congrW (l:List Axis)(x:Nat)(b:Bool)(h:x∈V)(f g:Nat→Nat)(eq:∀y∈V,f y=g y):
    sum l x b f=sum l x b g:=by
  exact act l _ _ (fun y v=>by unfold weight;rw [eq y v]) x h
theorem switch (l:List Axis)(x:Nat)(b:Bool)(n:l.length=6)(k:List Axis)(f:Nat→Axis→Nat):
    sum l x b (fun y=>total k (f y))=total k (fun a=>sum l x b (fun y=>f y a)):=by
  induction k with
  | nil=>exact constant l x b n 0
  | cons a k ih=>
    change sum l x b (fun y=>f y a+total k (f y))=sum l x b (fun y=>f y a)+total k (fun a=>sum l x b (fun y=>f y a))
    rw [addW,ih]
theorem pair (l:List Axis)(n:l.length=6)(g:Graph)(a c:Axis)(ha:a∈l)(hc:c∈l)
    (odd:∀y∈V,even (shape (on g) a c y)=false)(x:Nat)(h:x∈V)(b:Bool):
    sum l x b (fun y=>equal (on g y a) (on g y c))=16:=by
  let f:=fun y=>equal (on g y a) (on g y c)
  have t(y:Nat)(v:y∈V):f y+f (step (step y a) c)=1:=by
    have d:∀u v w z:Bool,even (u,v,w,z)=false→equal u w+equal v z=1:=by decide +kernel
    unfold f;rw [same g (step y a) c,commute y a c,same]
    exact d _ _ _ _ (odd y v)
  have q:=congrW l x b h _ _ t
  rw [addW,turned l x b (fun y=>f (step y c)) a ha,turned l x (!b) f c hc,Bool.not_not,constant _ _ _ n] at q
  change sum l x b f=16;omega
end Fiber78
end

-- phase78/Six78.lean
section
namespace Six78
open Core75 Degree75 Fold75 Orbit78 Shared78 Bound75
open Fiber78
set_option maxRecDepth 5400
set_option maxHeartbeats 900000
def w (l:List Axis)(g:Graph)(x:Nat):=total l fun i=>(on g x i).toNat
theorem vertex (L:List Axis)(hn:L.length=6)(f:Axis→Bool):
    6*total L (fun a=>(f a).toNat)+4*charge (total L (fun a=>(f a).toNat)+1)=4+total L (fun a=>total L (fun b=>equal (f a) (f b))):=by
  let u:=total L (fun a=>(f a).toNat)
  let n:=total L (fun a=>(!f a).toNat)
  have w:u+n=6:=by
    unfold u n;rw [←add]
    have a(x:Axis):(f x).toNat+(!f x).toNat=1:=by cases f x <;>rfl
    simp [a,const,hn]
  have t (a:Axis):total L (fun b=>equal (f a) (f b))=u*(f a).toNat+n*(!f a).toNat:=by
    cases e:f a
    · simp [n,equal]
    · simp [u,equal]
  simp only [t,add,scale]
  change 6*u+4*charge (u+1)=4+(u*u+n*n)
  have b:∀x:Fin 7,6*x.val+4*charge (x.val+1)=4+(x.val*x.val+(6-x.val)*(6-x.val)):=by decide +kernel
  rw [show n=6-u by omega]
  exact b ⟨u,by omega⟩

theorem incidence (g:Graph)(l:List Axis)(nd:l.Nodup)(n:l.length=6)
    (odd:∀x∈V,∀a∈l,∀c∈l,a≠c→even (shape (on g) a c x)=false)
    (x:Nat)(hx:x∈V)(b:Bool):
    3*sum l x b (w l g)+2*sum l x b (fun y=>charge (w l g y+1))=400:=by
  let eq:=fun y a c=>equal (on g y a) (on g y c)
  have e(a:Axis)(ha:a∈l)(c:Axis)(hc:c∈l):
      sum l x b (fun y=>eq y a c)=16+if c=a then 16 else 0:=by
    by_cases h:c=a
    · subst c;simp [eq,equal,constant _ _ _ n]
    rw [if_neg h,Nat.add_zero]
    exact Fiber78.pair l n g a c ha hc (fun y h'=>odd y h' a ha c hc (Ne.symm h)) x hx b
  have v(a:Axis)(ha:a∈l):sum l x b (fun y=>total l (eq y a))=112:=by
    rw [switch l x b n,totalCong _ _ _ (e a ha),add,const,n,pick _ nd a (fun _=>16),if_pos ha]
  have m:sum l x b (fun y=>total l (fun a=>total l (eq y a)))=672:=by
    rw [switch l x b n,totalCong _ _ _ v,const,n]
  have t:=congrW l x b hx _ _ (fun y _=>vertex l n (on g y))
  change sum l x b (fun y=>6*w l g y+4*charge (w l g y+1))=
     sum l x b (fun y=>4+total l (fun a=>total l (eq y a))) at t
  simp only [addW,factor,constant _ _ _ n,m] at t
  omega
theorem cap (g:Graph)(i j:Axis)(ne:i≠j)(o:oddShores g i):
    total (common i j) (dir (on g))≤1056:=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  have mem(a:Axis)(q:a∈L):a≠i:=by
    have b:decide (a≠i∧a≠j)=true:=(List.mem_filter.mp q).2
    exact (of_decide_eq_true b).1
  have lim(x:Nat)(hx:x∈V):walk L (w L g) x≤264:=by
    have b:=incidence g L nd n (fun u v a h c k d=>o u (List.mem_range.mp v) a c d (mem a h) (mem c k)) x hx
    have t:=b true;have z:=b false
    have u:=whole L x (w L g)
    omega
  have y:=totalLe _ _ _ lim
  rw [times,n,const,vLen]at y
  unfold w at y
  rw [swapTotals V L]at y
  change 64*total (common i j) (dir (on g))≤_ at y
  omega
end Six78
end

-- phase78/glue/PairBase78.lean
section
namespace PairBase78
open Shared78 Core75 Fold75 Bound75 Repair75

def ShrinkN (n:Nat) := ∀ (i j : Axis), i≠j → ∀ f : Nat → Bool,
  part (common i j) (slope f) ≤ n →
  ∃ t, potential i j (slope f) t ∧
    (volume t=0 ∨ 2*volume t+4 ≤ part (common i j) (slope f))

def NoEvenN (n:Nat) := ∀ (g h : Graph) (i j : Axis), i≠j → free g → 683≤edgeCount g →
  oddShores h i → distance g h ≤ n →
  (∀x∈V, even (shape (on h) i j x)=true) → False

abbrev Shrink16 := ShrinkN 16
abbrev NoEven16 := NoEvenN 16

def col (g : Graph) (a:Axis) := total (Edge76.lower a) (fun x=>(on g x a).toNat)
def polarity (g:Graph) (i j:Axis) (v:Nat) :=
  total (common i j) (fun a=> if col g a%2=v then 1 else 0)
def minority (g:Graph)(i j:Axis) := min (polarity g i j 0) (polarity g i j 1)
end PairBase78
end

-- phase78/glue/Parity78.lean
section
namespace PairBase78
open Core75 Fold75 Degree75 Repair75 Bound75 Shared78
set_option maxHeartbeats 800000
def half (f:Nat→Nat)(i:Axis)(x:Nat):=if !x.testBit i.val then f x else 0
theorem double (f:Nat→Nat)(i:Axis)(h:∀x,f (step x i)=f x):
    total V f=2*total V (half f i):=by
  have key(x:Nat):f x=half f i x+half f i (step x i):=by
    simp only [half,Edge76.bit,h]
    cases x.testBit i.val <;>simp
  have w:=totalCong V _ _ (fun x _=>key x)
  rw [add,repeatSum (half f i) i]at w
  omega
theorem four (f:Nat→Nat)(i j:Axis)(ne:i≠j)(a:∀x,f (step x i)=f x)
    (b:∀x,f (step x j)=f x):∃w,total V f=4*w:=by
  have u:=double f i a
  have v:=double (half f i) j (by intro x;simp [half,Edge76.stay x j i (Ne.symm ne),b])
  exact ⟨total V (half (half f i) j), by omega⟩
theorem dc (g:Graph)(i:Axis):dir (on g) i=2*col g i:=by
  unfold dir col Edge76.lower;rw [filtered]
  exact double (fun x=>(on g x i).toNat) i (fun x=>by simp [same])
def m (g:Graph)(i j:Axis)(x:Nat):=(on g x i).toNat+(on g (step x j) i).toNat+
  (on g x j).toNat+(on g (step x i) j).toNat
theorem commonParity (g:Graph)(i j:Axis)(ne:i≠j)
    (odd:∀x∈V,even (shape (on g) i j x)=false): col g i%2=col g j%2:=by
  let f:=fun x => m g i j x / 2
  have a(x:Nat):f (step x i)=f x:=by
    simp only [f,m,commute x i j,twice,same]
    omega
  have b(x:Nat):f (step x j)=f x:=by
    simp only [f,m,commute x j i,twice,same]
    omega
  obtain ⟨w,size⟩:=four f i j ne a b
  have key:∀a b c d:Bool,even (a,b,c,d)=false →
      let y:=a.toNat+b.toNat+c.toNat+d.toNat; y=1+2*(y/2):=by decide +kernel
  have p(x:Nat)(hx:x∈V):m g i j x=1+2*f x:=key _ _ _ _ (odd _ hx)
  have u:=totalCong V _ _ p
  rw [add,const,vLen,scale,size] at u
  unfold m at u
  simp only [add] at u
  rw [repeatSum (fun x=>(on g x i).toNat) j,repeatSum (fun x=>(on g x j).toNat) i] at u
  change dir (on g) i+dir (on g) i+dir (on g) j+dir (on g) j=_ at u
  rw [dc,dc] at u;omega

theorem oddSame (g:Graph)(k:Axis)(ho:oddShores g k)(i j:Axis)(ik:i≠k)(jk:j≠k):
    col g i%2=col g j%2:=by
  by_cases ne:i=j
  · rw [ne]
  exact commonParity g i j ne (fun x hx=>ho x (List.mem_range.mp hx) i j ne ik jk)

theorem equalCol (g h:Graph)(i:Axis)
    (e:total (Edge76.lower i) (fun x=>(diff g h x i).toNat)=0):col g i=col h i:=by
  have key:∀a b:Bool,a.toNat≤b.toNat+(a ^^ b).toNat ∧ b.toNat≤a.toNat+(a ^^ b).toNat:=by decide +kernel
  have u:=totalLe (Edge76.lower i) _ _ (fun x _=>(key (on g x i) (on h x i)).1)
  have v:=totalLe (Edge76.lower i) _ _ (fun x _=>(key (on g x i) (on h x i)).2)
  unfold diff at e
  rw [add,e] at u v
  unfold col;omega

theorem necessary (g h:Graph)(i j:Axis)(ne:i≠j)(ho:oddShores h i):
    minority g i j≤part (common i j) (diff g h):=by
  let v:=1-(col h j%2)
  have ult:v≤1:=by unfold v;omega
  have hlow:minority g i j≤polarity g i j v:=by
    unfold minority
    by_cases t:v=0
    · rw [t];omega
    · rw [show v=1 by omega];omega
  apply Nat.le_trans hlow
  unfold polarity part
  apply totalLe;intro a ha
  have sym:=oddSame h i ho a j ((memCommon _ _ _).mp ha).1 (Ne.symm ne)
  split
  · by_cases z:total (Edge76.lower a) (fun x=>(diff g h x a).toNat)=0
    · have e:=equalCol g h a z;unfold v at *;omega
    · omega
  · exact Nat.zero_le _
end PairBase78
end

-- phase78/glue/Pair78.lean
section
namespace PairBase78
open Shared78 Core75 Fold75 Repair75 Bound75
set_option maxHeartbeats 900000
theorem ordered (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤n)
    (ord:part (common i j) (diff g s) ≤ part (common i j) (diff g r)):
    ∃h,allOdd h ∧ distance g h+min 2 (part (common i j) (diff g r))≤distance g r+distance g s:=by
  let disc:=part (common i j) (diff r s)
  let dropped:=part (common i j) (diff g r)
  have t:=triangle r s g (common i j)
  have v₁:=leAll i j (diff g r)
  rw [distEq] at v₁
  have v₂:=leAll i j (diff g s)
  rw [distEq] at v₂
  have cap:disc≤n:=by unfold disc;omega
  have bigDrop:disc≤2*dropped:=by unfold dropped disc;omega
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u v
  have c:disc=part (common i j) (slope w):=eqC _ _ _ _ hw
  obtain ⟨f,hf,smallCut⟩:=cut i j ne w (c ▸ cap)
  rw [←c] at smallCut
  have pot:potential i j (diff r s) f:=fun x hx a ha=>(hw _ hx _ ha).trans (hf _ hx _ ha)
  let h:=stitch r s j f
  have b:=cost g r s i j f
  change distance g h+dropped≤_ at b
  have sh:=shores r s i j f pot u v
  have D:distance g h+min 2 dropped≤distance g r+distance g s:=by omega
  rcases uniform h i j ne sh.1 sh.2 with yes|no
  · exact ⟨h,yes,D⟩
  · exact (evenOff g h i j ne sq big sh.1 (by omega) no).elim

def more (g r s:Graph)(i j:Axis):=
  max (part (common i j) (diff g r)) (part (common i j) (diff g s))
theorem paired (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤n):
    ∃h,allOdd h ∧ distance g h+min 2 (more g r s i j)≤distance g r+distance g s:=by
  unfold more
  by_cases t:part (common i j) (diff g s)≤part (common i j) (diff g r)
  · rw [Nat.max_eq_left t]
    exact ordered n cut evenOff g r s sq big i j ne u v upper t
  · have z:part (common j i) (diff g r)≤part (common j i) (diff g s):=by rw [commC];omega
    obtain ⟨h,a,b⟩:=ordered n cut evenOff g s r sq big j i (Ne.symm ne) v u (by omega) z
    rw [commC] at b
    exact ⟨h,a,by omega⟩

theorem pair (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j):
    min (n+1) (tau+min 2 (minority g i j)) ≤ distance g r+distance g s:=by
  by_cases cap:distance g r+distance g s≤n
  · obtain ⟨h,ho,t⟩:=paired n cut evenOff g r s sq big i j ne u v cap
    have lower:=prior _ ho
    have p:=necessary g r i j ne u
    unfold more at t
    omega
  · omega

theorem equality (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (eq:distance g r+distance g s=tau)(bound:tau≤n):
    part (common i j) (diff g r)=0 ∧ part (common i j) (diff g s)=0 ∧
      ∃h,allOdd h ∧ distance g h=tau:=by
  obtain ⟨h,a,b⟩:=paired n cut evenOff g r s sq big i j ne u v (by omega)
  have p:=prior _ a
  unfold more at b
  exact ⟨by omega, by omega, h,a,by omega⟩

end PairBase78
end

-- phase78/glue/Profile78.lean
section
namespace PairBase78
open Core75 Shared78 Fold75 Bound75
set_option maxHeartbeats 850000
theorem length (i j:Axis)(ne:i≠j):(common i j).length=6:=by
  have h:∀i j:Axis,i≠j → (common i j).length=6:=by decide +kernel
  exact h i j ne

theorem paritySplit (g:Graph)(i j:Axis)(ne:i≠j):
    polarity g i j 0+polarity g i j 1=6:=by
  unfold polarity;rw [←add]
  have t(a:Axis):(if col g a%2=0 then 1 else 0)+(if col g a%2=1 then 1 else 0)=1:=by
    split <;>split <;>omega
  rw [totalCong _ _ _ (fun a _=>t a),const,length _ _ ne]

def isA (g:Graph)(k:Axis):=col g k=88 ∧ ∀a,a≠k→col g a=85

theorem aLight (g:Graph)(k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k):
    minority g i j=1:=by
  have v(a:Axis):(if col g a%2=0 then 1 else 0)=(if a=k then 1 else 0):=by
    by_cases h:a=k
    · subst a;simp [A.1]
    · simp [h,A.2 a h]
  have p:polarity g i j 0=1:=by
    unfold polarity
    rw [totalCong _ _ _ (fun a _=>v a),pick (common i j) (List.filter_sublist.nodup Sites75.nodup) k (fun _=>1)]
    rw [if_pos ((memCommon _ _ _).mpr ⟨Ne.symm ik,Ne.symm jk⟩)]
  have t:=paritySplit g i j ne
  unfold minority;omega

theorem light (n:Nat)(cut:ShrinkN n)(evenOff:NoEvenN n)(lower:15≤n)
    (g r s:Graph)(sq:free g)(big:683≤edgeCount g)(prior:∀h,allOdd h → 15≤distance g h)
    (k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k)(u:oddShores r i)(v:oddShores s j):
    16 ≤ distance g r+distance g s:=by
  have h:=pair n cut evenOff g r s sq big 15 prior i j ne u v
  rw [aLight g k i j A ne ik jk] at h
  omega
end PairBase78
end

-- phase78/Twin78.lean
section
namespace Twin78
open Shared78 Core75 Degree75 Fold75 Repair75 Bound75 PairBase78 Join78
set_option maxHeartbeats 720000
set_option maxRecDepth 4300
theorem trim:ShrinkN 26:=by
  intro i j ne f h
  obtain ⟨t,k,_,q⟩:=Shrink78.general i j ne f h
  exact ⟨t,k,q⟩
theorem excludeEven:NoEvenN 26:=by
  intro g h i j ne sq big odd dist evenH
  have c:=Six78.cap h i j ne odd
  have part:=Common78.split i j ne (dir (on g))
  have z:total axes (dir (on g))=2*edgeCount g:=countG g
  have cmp(k:Axis):dir (on g) k≤dir (on h) k+dir (diff g h) k:=by
    unfold dir;rw [←add];apply totalLe;intro x _
    unfold diff;cases on g x k <;>cases on h x k <;>decide
  have d:=totalLe (common i j) _ _ (fun k _=>cmp k)
  rw [add] at d
  have key:∀a b c d u v w z:Bool,solid (a,b,c,d)=0 → even (u,v,w,z)=true →
      mass (a,b,c,d)≤2+mass (a^^u,b^^v,c^^w,d^^z):=by decide +kernel
  have p(x:Nat)(hx:x∈V):mass (shape (on g) i j x)≤2+mass (shape (diff g h) i j x):=
      key _ _ _ _ _ _ _ _ (noSolid g sq i j ne x hx) (evenH x hx)
  have u:=totalLe _ _ _ p
  simp only [add,const,vLen]at u
  change census (on g) i j mass≤256*2+census (diff g h) i j mass at u
  rw [massSum,massSum]at u
  have e:=Common78.split i j ne (dir (diff g h))
  rw [diffCount]at e
  omega

theorem stitch (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (upper:distance g r+distance g s≤26):
    ∃h,allOdd h ∧ distance g h+min 2 (more g r s i j)≤distance g r+distance g s:=
  paired 26 trim excludeEven g r s sq big i j ne u v upper
theorem pair (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j):
    min 27 (tau+min 2 (minority g i j)) ≤ distance g r+distance g s:=
  PairBase78.pair 26 trim excludeEven g r s sq big tau prior i j ne u v
theorem light (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (prior:∀h,allOdd h → 15≤distance g h)
    (k i j:Axis)(A:isA g k)(ne:i≠j)(ik:i≠k)(jk:j≠k)(u:oddShores r i)(v:oddShores s j):
    16 ≤ distance g r+distance g s:=
  PairBase78.light 26 trim excludeEven (by decide) g r s sq big prior k i j A ne ik jk u v
theorem equality (g r s:Graph)(sq:free g)(big:683≤edgeCount g)
    (tau:Nat)(prior:∀h,allOdd h → tau≤distance g h)
    (i j:Axis)(ne:i≠j)(u:oddShores r i)(v:oddShores s j)
    (eq:distance g r+distance g s=tau)(bound:tau≤26):
    part (common i j) (diff g r)=0 ∧ part (common i j) (diff g s)=0 ∧
      ∃h,allOdd h ∧ distance g h=tau:=
  PairBase78.equality 26 trim excludeEven g r s sq big tau prior i j ne u v eq bound
end Twin78
end

-- phase78/Refine78.lean
section
namespace Refine78
open Shared78 Core75 Fold75 Degree75 PairBase78
set_option maxRecDepth 4200
set_option maxHeartbeats 950000
def p (u:Nat):=Price78.p 6 u
theorem tariffs (u:Nat)(h:u≤64):
    let c:=p u
    let v:=min u (64-u)
    (c≤15 → 14*v≤3*c) ∧ (c≤21 → 4*v≤c) ∧ (c≤23 → 11*v≤3*c):=by
  have z:∀k:Fin 65,let c:=p k.val
            let v:=min k.val (64-k.val)
            (c≤15 → 14*v≤3*c) ∧ (c≤21 → 4*v≤c) ∧ (c≤23 → 11*v≤3*c):=by decide +kernel
  exact z ⟨u,by omega⟩
theorem price (l d:Nat)(d0:d≤26)(a:3*l≤d)(b:d≤23→11*l≤3*d)(c:d≤21→4*l≤d)
    (e:d≤15→14*l≤3*d)(f:d<6→l=0):p l≤d:=by
  have z:∀x:Fin 9,∀y:Fin 27,let l:=x.val;let d:=y.val
         3*l≤d → (d≤23→11*l≤3*d)→(d≤21→4*l≤d)→(d≤15→14*l≤3*d)→(d<6→l=0)→ p l≤d:=by
    decide +kernel
  exact z ⟨l,by omega⟩ ⟨d,by omega⟩ a b c e f
theorem select (i j:Axis)(ne:i≠j)(f:Nat→Bool)(q:part (common i j) (slope f)≤26):
    ∃ t,potential i j (slope f) t ∧ volume t≤8 ∧
      3*volume t≤part (common i j) (slope f) ∧ p (volume t)≤part (common i j) (slope f):=by
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have n:L.length=6:=Common78.size i j ne
  have b:=Shrink78.aggregate L nd n f
  change part L _≤26 at q
  have h:=b 3 1 (fun u v e=>by have t:=Price78.medium u v (by omega);omega)
  have q0:3*volume (Shrink78.select L f)≤part L (slope f):=by omega
  refine ⟨Shrink78.select L f,fun x _ a m=>Shrink78.stable L f a m x,by omega,q0,?_⟩
  change _ ≤ part L (slope f)
  refine price _ _ q q0 ?_ ?_ ?_ ?_
  · intro m
    exact b 11 3 (fun u v e=>(tariffs u v).2.2 (Nat.le_trans e m))
  · intro m
    have t:=b 4 1 (fun u v e=>by have h:4*min u (64-u)≤Price78.p 6 u:=(tariffs u v).2.1 (Nat.le_trans e m);omega)
    omega
  · intro m
    exact b 14 3 (fun u v e=>(tariffs u v).1 (Nat.le_trans e m))
  · intro m
    have w:=b 1 0 (fun u v e=>by have t:=(Price78.small u v (by omega)).2;omega)
    omega
end Refine78
end

-- phase78/BaseTri78.lean
section
namespace BaseTri78
open Core75 Fold75 Repair75 Shared78 Bound75
set_option maxHeartbeats 800000
set_option maxRecDepth 3900
def single (E:Lab)(a:Axis):=total (Edge76.lower a) fun x=>(E x a).toNat
def extra (i j k:Axis):=(common i j).filter (fun a=>a≠k)
def outside (i j k:Axis)(g r:Graph):=
  distance g r-single (diff g r) i-single (diff g r) j-single (diff g r) k
theorem parts (i j:Axis)(ne:i≠j)(g r:Graph):
    part (common i j) (diff g r)+single (diff g r) i+single (diff g r) j=distance g r:=by
  rw [←distEq];exact Common78.split i j ne _
theorem split (i j k:Axis)(ki:k≠i)(kj:k≠j)(E:Lab):
    part (extra i j k) E+single E k=part (common i j) E:=by
  let l:=common i j
  have nd:l.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have t:k∈l:=(memCommon _ _ _).mpr ⟨ki,kj⟩
  have s:total l (fun i=>if i=k then single E i else 0)=single E k:=by rw [pick _ nd,if_pos t]
  rw [←s]
  unfold part extra
  rw [filtered,←add]
  apply totalCong; intro a _;by_cases e:a=k <;>simp [single,e]
theorem extraPart (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r:Graph):
    part (extra i j k) (diff g r)=outside i j k g r:=by
  have a:=split i j k ki kj (diff g r)
  have b:=parts i j ne g r
  unfold outside;omega
theorem restore (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r:Graph):
    outside i j k g r+single (diff g r) k+single (diff g r) i+single (diff g r) j=distance g r:=by
  rw [←extraPart i j k ne ki kj,split i j k ki kj,parts i j ne]
theorem kept (g r:Graph)(i:Axis)(keep:agrees g r i):single (diff g r) i=0:=by
  unfold single
  have z(x:Nat)(h:x∈Edge76.lower i):(diff g r x i).toNat=0:=by
    simp [diff,keep x (List.mem_filter.mp h).1]
  rw [totalCong _ _ _ z,const,Nat.mul_zero]

def require (u:Nat):=max (Refine78.p u) (15+Refine78.p u/2-u)
structure Link (i j k:Axis)(g r s:Graph)(u:Nat):Prop where
  small:u≤8
  high:require u≤distance g r+distance g s
  left:15≤distance g s+single (diff g r) j+u
  right:15≤distance g r+single (diff g s) i+u
  spread:Refine78.p u≤outside i j k g r+outside i j k g s+u

theorem link (i j k:Axis)(ne:i≠j)(ki:k≠i)(kj:k≠j)(g r s:Graph)
    (sq:free g)(big:683≤edgeCount g)(prior:∀h,allOdd h→15≤distance g h)
    (u:oddShores r i)(v:oddShores s j)(keep:agrees g r i)(keep':agrees g s j)
    (cap:distance g r+distance g s≤26):∃l, Link i j k g r s l:=by
  let C:=common i j
  have t:=triangle r s g C
  have a:=parts i j ne g r
  have b:=parts i j ne g s
  rw [kept _ _ _ keep] at a
  rw [kept _ _ _ keep'] at b
  unfold C at t
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u v
  have c:=eqC _ _ _ _ hw
  obtain ⟨f,hf,size,bd,lo⟩:=Refine78.select i j ne w (by omega)
  rw [←c] at bd lo
  have pot:potential i j (diff r s) f:=fun x hx d hd=>(hw _ hx _ hd).trans (hf _ hx _ hd)
  have rev:potential j i (diff s r) f:=by
    intro x hx d hd
    rw [commC] at hd
    simpa only [diff,Bool.xor_comm] using pot x hx d hd
  have e(x y:Axis)(st:x≠y)(R S:Graph)(o:oddShores R x)(q:oddShores S y)
      (p:potential x y (diff R S) f):
      15+part (common x y) (diff g R)≤distance g R+distance g S+volume f:=by
    have d:=cost g R S x y f
    have h:=shores R S x y f p o q
    rcases uniform _ _ _ st h.1 h.2 with ok|no
    · have l:=prior _ ok;omega
    by_cases short:distance g (stitch R S y f)≤26
    · exact (Twin78.excludeEven g _ x y st sq big h.1 short no).elim
    omega
  have l:=e i j ne r s u v pot
  have m:=e j i (Ne.symm ne) s r v u rev
  rw [commC]at m
  have cut:single (diff r s) k≤volume f:=by
    have eq:single (diff r s) k=single (slope f) k:=by
      apply totalCong;intro x hx
      rw [pot _ (List.mem_filter.mp hx).1 _ ((memCommon _ _ _).mpr ⟨ki,kj⟩)]
    rw [eq];exact slopeLe _ _
  have h:=triangle r s g (extra i j k)
  rw [extraPart i j k ne ki kj g r,extraPart i j k ne ki kj g s]at h
  have splitC:=split i j k ki kj (diff r s)
  refine ⟨volume f,size,?_,by omega,by omega,by omega⟩
  unfold require
  omega
end BaseTri78
end

-- phase79/Cut79.lean
section
namespace Cut79
open Core75 Fold75 Bound75 Repair75 Shared78
set_option maxRecDepth 4800
set_option maxHeartbeats 700000
theorem bound (i j:Axis)(ne:i≠j)(g r s:Graph):
    part (common i j) (diff r s) ≤ distance g r+distance g s:=by
  have n:=triangle r s g (common i j)
  have a:=BaseTri78.parts i j ne g r
  have b:=BaseTri78.parts i j ne g s
  omega
theorem choose (i j:Axis)(ne:i≠j)(r s:Graph)(u:oddShores r i)(v:oddShores s j)
    (cap:part (common i j) (diff r s)≤31):
    ∃f,potential i j (diff r s) f ∧ volume f≤10 ∧ 3*volume f≤part (common i j) (diff r s):=by
  obtain ⟨w,hw⟩:=discrepancy _ _ _ _ u v
  have c:=eqC _ _ _ _ hw
  let L:=common i j
  have nd:L.Nodup:=List.filter_sublist.nodup Sites75.nodup
  have six:L.length=6:=Common78.size i j ne
  have test:∀m:Fin 65,Price78.p 6 m.val≤31→3*min m.val (64-m.val)≤Price78.p 6 m.val:=by decide +kernel
  have q:part L (slope w)≤31:=by unfold L;omega
  have h:=Shrink78.aggregate L nd six w 3 1 (fun n a b=>by
    have z:3*min n (64-n)≤Price78.p 6 n:=test ⟨n,by omega⟩ (Nat.le_trans b q)
    omega)
  refine ⟨Shrink78.select L w,fun x hx a m=>(hw x hx a m).trans (Shrink78.stable L w a m x),by omega,?_⟩
  rw [c]
  change _ ≤ part L (slope w)
  omega
end Cut79
end

-- phase78/triangle/Gauge78.lean
section
namespace Gauge78

-- Charge twice the edge contribution to L - 2 (mean gauge distance).
-- t counts the three gauges in which this edge switches.
def cost (n changed t : Int) (edited : Bool) : Int :=
  if edited then 2*(n-changed)-(4-t) else 2*changed-t

theorem common (t:Int)(h:0≤t ∧ t≤2)(b:Bool):
    0≤cost 3 t t b ∧ (t=1 → cost 3 t t b=1) ∧
    (t=0 → cost 3 t t b=0 → b=false) ∧ (t=2 → cost 3 t t b=0 → b=true):=by
  cases b <;> simp [cost] <;> omega

theorem distinguished (t owner sites:Int)(b:Bool)(h:0≤owner ∧ owner≤t)
    (occ:t≤sites ∧ sites≤2):
    -sites≤cost 2 (t-owner) t b ∧
    (sites=1 → t=1 → cost 2 (t-owner) t b = -1 →
      ((owner=1 ∧ b=false) ∨ (owner=0 ∧ b=true))):=by
  cases b <;> simp [cost] <;> omega

def E (s:Nat):Nat:=
  [0,0,1,2,4,5,7,9,12,13,15,17,20,22,25,28,32,33,35,37,40,42,45,48,
   52,54,57,60,64,67,71,75,80][s]?.getD 0

theorem edgeRec (u v:Nat)(h:u+v≤32):
    E u + E v + min u v ≤ E (u+v):=by
  have test : ∀ a b :Fin 33, a.val+b.val≤32 →
       E a.val+E b.val+min a.val b.val≤E (a.val+b.val):=by decide +kernel
  exact test ⟨u,by omega⟩ ⟨v,by omega⟩ h

theorem sixCap (s:Nat)(z:s≤32)(low:6*s≤31+2*E s):
   s≤10 ∧ 3*s+2*E s≤6*s:=by
  have h:∀ x:Fin 33,6*x.val≤31+2*E x.val →
     x.val≤10 ∧ 3*x.val+2*E x.val≤6*x.val:=by decide +kernel
  exact h ⟨s,by omega⟩ low

theorem residual (s L tau E5 E8:Nat)(h:s≤15)(short:L≤32)(bad:L<2*tau)
    (inc:E5≤E8)(maxedges:E8≤E s)
    (price:2*tau+s≤L+E5)(separate:7*s≤L+2*E8):
    s=6 ∨ s=7 ∨ s=8:=by
  have test:∀ u:Fin 16,u.val<E u.val → 7*u.val≤32+2*E u.val →
      u.val=6 ∨ u.val=7 ∨ u.val=8:=by decide +kernel
  have l:s<E s:=by omega
  have b:7*s≤32+2*E s:=by omega
  exact test ⟨s,by omega⟩ l b

theorem equalSix (L tau changed exterior : Int)
    (equality:L+1=2*tau)
    (swaps:0=48-2*(7-changed)-2*(12+2*changed+exterior))
    (full:12+changed+exterior≤tau):33≤L:=by omega

theorem other (s E8 diff L tau : Nat) (size:s=7 ∨ s=8)
    (mx:E8≤E s)(sep:7*s+diff≤L+2*E8)(bad:L<2*tau)
    (colors:E8≤E (s-1)+diff ∨ 48+tau≤2*L):33≤L:=by
  rcases size with h|h <;> subst s <;> simp [E] at * <;>omega
end Gauge78
end

-- phase79/Inside79.lean
section
namespace Inside79
open Core75 Shared78 Orbit78 Boundary78 Gauge78
set_option maxHeartbeats 650000
set_option maxRecDepth 4300
abbrev Mark := Nat→Bool
def twiceIn (m:Mark)(a:Axis)(x:Nat):=(m x && m (step x a)).toNat
def sizeIn (l:List Axis)(m:Mark)(x:Nat):=total l (fun a=>twiceIn m a x)
def countIn (l:List Axis)(m:Mark):=walk l (sizeIn l m)
theorem side (l:List Axis)(m:Mark)(x:Nat)(a:Axis):
    walk l (twiceIn m a) x≤ct l m x:=by
  apply mono;intro y
  unfold twiceIn;cases m y <;>cases m (step y a) <;>decide
theorem one (l:List Axis)(m:Mark)(x:Nat)(a:Axis):
    walk l (twiceIn m a) (step x a)=walk l (twiceIn m a) x:=by
  rw [←shift]
  have t(y:Nat):twiceIn m a (step y a)=twiceIn m a y:=by simp [twiceIn,twice,Bool.and_comm]
  simp only [t]
theorem localBd (l:List Axis)(m:Mark)(x:Nat)(h:ct l m x≤32):
    countIn l m x≤2*E (ct l m x):=by
  induction l generalizing x with
  | nil=>exact Nat.zero_le _
  | cons a l ih=>
    change ct l m x+ct l m (step x a)≤32 at h
    have w:=ih x (by omega)
    have z:=ih (step x a) (by omega)
    have d:=side l m x a
    have f:=side l m (step x a) a
    rw [one] at f
    have q:=edgeRec _ _ h
    have t:sizeIn (a::l) m=(fun x=>twiceIn m a x+sizeIn l m x):=rfl
    unfold countIn at *
    rw [walk,t,mix,mix,one]
    change _ ≤ 2*E (ct l m x+ct l m (step x a))
    omega
theorem increasing (a b:Nat)(ab:a≤b)(small:b≤32):E a≤E b:=by
  have z:=edgeRec a (b-a) (by omega)
  rw [show a+(b-a)=b by omega] at z
  omega
theorem internal (m:Mark)(h:volume m≤32):
    total V (sizeIn axes m)≤2*E (volume m):=by
  have bd(x:Nat)(hx:x∈V):countIn axes m x≤2*E (volume m):=by
    have b:ct axes m x≤volume m:=limited axes Sites75.nodup x hx (fun y=>(m y).toNat)
    have q:=increasing _ _ b h
    have y:=localBd axes m x (by omega)
    omega
  have w:=totalLe V _ _ bd
  rw [countIn,times,const] at w
  change 256*total V (sizeIn axes m)≤256*(2*E (volume m)) at w
  omega
end Inside79
end

-- phase80/Boundary80.lean
section
namespace Boundary80
open Core75 Degree75 Shared78 Orbit78 Boundary78
set_option maxRecDepth 18500
set_option maxHeartbeats 8000000
def p (u:Nat) := ([0,7,12,17,20,25,28,31,32,37,40,43,44,47,48,49,48,53,56,59,60,63,64,65,64,67,68,69,68,69,68,67,64,69,72,75,76,79,80,81,80,83,84,85,84,85,84,83,80,83,84,85,84,85,84,83,80,81,80,79,76,75,72,69,64,69,72,75,76,79,80,81,80,83,84,85,84,85,84,83,80,83,84,85,84,85,84,83,80,81,80,79,76,75,72,69,64,67,68,69,68,69,68,67,64,65,64,63,60,59,56,53,48,49,48,47,44,43,40,37,32,31,28,25,20,17,12,7,0] : List Nat)[u]?.getD 0
theorem recurrence (a b:Nat)(va:a≤64)(vb:b≤64):
    p (a+b)≤Price78.p 6 a+Price78.p 6 b+(a-b)+(b-a):=by
  have test:∀x y:Fin 65,p (x.val+y.val)≤Price78.p 6 x.val+Price78.p 6 y.val+
    (x.val-y.val)+(y.val-x.val):=by decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩
theorem lower7 (l:List Axis)(f:Nat→Bool)(n:l.length=7)(x:Nat):
    2*p (ct l f x)≤bd l f x:=by
  cases l with
  | nil=>simp at n
  | cons a l=>
    have len:l.length=6:=by simp only [List.length_cons]at n;omega
    have h:=lower l f (by omega) x
    have j:=lower l f (by omega) (step x a)
    have z:=Boundary78.gap l f a x
    have b:=Boundary78.gap l f a (step x a)
    rw [twice,symmetric] at b
    let e:=fun y=>(slope f y a).toNat
    have eq:rate (a::l) f=(fun y=>e y+rate l f y):=rfl
    have s:bd (a::l) f x=bd l f x+bd l f (step x a)+2*walk l e x:=by
      unfold bd;rw [walk,eq,mix,mix]
      have v:walk l e (step x a)=walk l e x:=symmetric _ _ _ _
      omega
    have v:=size l f x
    have w:=size l f (step x a)
    rw [len]at h j v w
    have pp:=recurrence _ _ v w
    rw [s]
    change 2*p (ct l f x+ct l f (step x a))≤_
    unfold e;omega
def select (l:List Axis)(f:Nat→Bool)(x:Nat):=if ct l f x≤64 then f x else !f x
theorem stable (l:List Axis)(f:Nat→Bool)(a:Axis)(h:a∈l)(x:Nat):
    slope f x a=slope (select l f) x a:=by
  have q:ct l f (step x a)=ct l f x:=invariant l _ x a h
  unfold slope select;rw [q]
  by_cases t:ct l f x≤64
  · simp [t]
  simp only [if_neg t]
  cases f x <;>cases f (step x a) <;>rfl
theorem counted (l:List Axis)(f:Nat→Bool)(n:l.length=7)(x:Nat):
    ct l (select l f) x=min (ct l f x) (128-ct l f x):=by
  have z(k:List Axis)(p:∀a∈k,a∈l)(y:Nat):ct k (select l f) y=
      if ct l f y≤64 then ct k f y else ct k (fun a=> !f a) y:=by
    induction k generalizing y with
    | nil=>
      change (select l f y).toNat=if ct l f y≤64 then (f y).toNat else (!f y).toNat
      unfold select;split <;>rfl
    | cons a k ih=>
      have h:ct l f (step y a)=ct l f y:=invariant l _ _ a (p _ (by simp))
      have w:=ih (fun b hb=>p b (List.mem_cons_of_mem _ hb))
      have r(f':Nat→Bool):ct (a::k) f' y=ct k f' y+ct k f' (step y a):=rfl
      simp only [r,w,h];split <;>rfl
  have j:ct l f x+ct l (fun a=> !f a) x=128:=by
    unfold ct;rw [←mix]
    have t(u:Nat):(f u).toNat+(!f u).toNat=1:=by cases f u <;>rfl
    simp only [t,Orbit78.uniform,n]
  rw [z l (fun _ h=>h) x]
  split <;>omega
theorem aggregate (l:List Axis)(nd:l.Nodup)(seven:l.length=7)(f:Nat→Bool)
    (a b:Nat)(c:∀u≤128,p u≤part l (slope f) → a*min u (128-u)≤b*p u):
    a*volume (select l f)≤b*part l (slope f):=by
  have bound(x:Nat)(hx:x∈V):2*(a*ct l (select l f) x)≤b*bd l f x:=by
    have z:=lower7 l f seven x
    have u:=limited l nd x hx (rate l f)
    rw [double] at u
    change bd l f x≤_ at u
    have s:=Boundary78.size l f x
    rw [seven]at s
    have q:=c (ct l f x) s (by omega)
    rw [←counted l f seven x] at q
    have e:=Nat.mul_le_mul_left b z
    rw [Nat.mul_left_comm b 2] at e
    omega
  have v:=totalLe V _ _ bound
  simp only [scale,ct,bd,times,seven,double] at v
  change 2*(a*(128*volume (select l f)))≤b*(128*(2*part l (slope f))) at v
  rw [Nat.mul_left_comm a 128, Nat.mul_left_comm b 128,Nat.mul_left_comm b 2] at v
  omega
theorem short (l:List Axis)(nd:l.Nodup)(seven:l.length=7)(f:Nat→Bool)
    (short:part l (slope f)≤29):
    14*volume (select l f)≤3*part l (slope f):=by
  have test:∀u:Fin 129,p u.val≤29→14*min u.val (128-u.val)≤3*p u.val:=by decide +kernel
  exact aggregate l nd seven f 14 3 (fun u v h=>test ⟨u,by omega⟩ (Nat.le_trans h short))
end Boundary80
end

-- phase79/Charge79.lean
section
namespace Charge79
open Core75 Fold75 Degree75 Shared78 Inside79
set_option maxRecDepth 5500
set_option maxHeartbeats 1250000
def exclusive (x y z:Bool):Prop := x.toNat+y.toNat+z.toNat≤1
instance(x y z:Bool):Decidable (exclusive x y z):=inferInstanceAs (Decidable (_≤1))
def unite (a b c:Mark):Mark:=fun x=>a x || b x || c x
def move (d a b:Bool):Nat:=(d ^^ (a ^^ b)).toNat
theorem edge : ∀x y z u v w a b c d:Bool,
    exclusive x y z → exclusive u v w → exclusive a b c →
    let l:=x || y || z
    let r:=u || v || w
    let n:=l.toNat+r.toNat
    let e:=(l && r).toNat
    let k:=if a || b || c then n else 0
    let X:=move d x u
    let Y:=move d y v
    let Z:=move d z w
    let h:=(if a then 0 else X)+(if b then 0 else Y)+(if c then 0 else Z)
    d.toNat+X+Y+Z+n ≤ 2*h+2*e+2*k ∧
    2*d.toNat+2*n ≤ 2*h+4*e+2*k:=by decide +kernel
def N (m:Mark)(a:Axis)(x:Nat):=(m x).toNat+(m (step x a)).toNat
def D (g r:Graph)(a:Axis)(x:Nat):=(diff g r x a).toNat
def K (m:Mark)(i j k a:Axis)(x:Nat):=if a=i ∨ a=j ∨ a=k then N m a x else 0
def sum (t:Axis→Nat→Nat):=total axes fun a=>total V (t a)
theorem totalD (g r:Graph):sum (D g r)=2*distance g r:=by
  rw [←distEq];unfold sum part
  rw [←scale];apply totalCong;intro a _
  unfold Edge76.lower;rw [filtered]
  exact PairBase78.double (D g r a) a (by intro x;simp [D,diff,same])
theorem totalI (m:Mark)(h:volume m≤32):sum (twiceIn m)≤2*Gauge78.E (volume m):=by
  unfold sum;rw [swapTotals];exact internal m h
theorem both (m:Mark)(a:Axis):total V (N m a)=2*volume m:=by
  unfold N;rw [add,repeatSum (fun x=>(m x).toNat) a]
  unfold volume;omega
theorem totalN (m:Mark):sum (N m)=16*volume m:=by
  unfold sum;simp only [both,const]
  change 8*(2*volume m)=_
  omega
theorem totalK (m:Mark)(i j k:Axis):sum (K m i j k)≤6*volume m:=by
  let t:=fun i a:Axis=> if a=i then 2*volume m else 0
  have one(b:Axis):total axes (t b)=2*volume m:=by
    unfold t;rw [pick _ Sites75.nodup,if_pos (Sites75.member b)]
  have bd(a:Axis):total V (K m i j k a)≤t i a+t j a+t k a:=by
    unfold K t
    by_cases h:a=i ∨ a=j ∨ a=k
    · simp only [if_pos h,both]
      rcases h with h|h|h <;>rw [if_pos h] <;> omega
    simp only [if_neg h,const,Nat.mul_zero,Nat.zero_le]
  have h:=totalLe axes _ _ (fun a _=>bd a)
  rw [add,add,one,one,one] at h
  unfold sum;omega
theorem le (f h:Axis→Nat→Nat)(ht:∀a x,x∈V→f a x≤h a x):sum f≤sum h:=
  totalLe _ _ _ (fun a _=>totalLe _ _ _ (ht a))
theorem plus (f h:Axis→Nat→Nat):sum (fun a x=>f a x+h a x)=sum f+sum h:=by
  simp only [sum,add]
theorem times (n:Nat)(f:Axis→Nat→Nat):sum (fun a x=>n*f a x)=n*sum f:=by
  simp only [sum,scale]
end Charge79
end

-- phase79/gauge/Pivot79.lean
section

namespace Pivot79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
open PairBase78 (half)
set_option maxRecDepth 6000
set_option maxHeartbeats 1100000

abbrev Mark := Nat → Bool
def meet (f g:Mark) : Mark := fun x=> f x && g x
def outside (i j k:Axis) := axes.filter fun a => a≠i ∧ a≠j ∧ a≠k

private theorem double (f:Nat→Nat)(i:Axis)(h:∀x∈V,f (step x i)=f x):
    total V f=2*total V (half f i):=by
  have key(x:Nat)(hx:x∈V):f x=half f i x+half f i (step x i):=by
    simp only [half,Edge76.bit,h x hx]
    cases x.testBit i.val <;>simp
  have w:=totalCong V _ _ key
  rw [add,repeatSum (half f i) i] at w
  omega

theorem orbitMass (L:List Axis) (nd:L.Nodup) (f:Nat→Nat)
    (inv:∀a∈L,∀x∈V,f (step x a)=f x):
    ∃w,total V f=2^L.length*w:=by
  induction L generalizing f with
  | nil => exact ⟨total V f,by simp⟩
  | cons k l ih =>
    have v:=double f k (inv k (by simp))
    obtain ⟨w,u⟩:=ih (List.nodup_cons.mp nd).2 (half f k) (by
      intro a ha x hx
      have neq:a≠k:= by intro eq;subst a;exact (List.nodup_cons.mp nd).1 ha
      simp only [half,Edge76.stay x a k neq,inv a (by simp [ha]) x hx])
    refine ⟨w,?_⟩
    rw [v,u,List.length_cons,Nat.pow_succ,Nat.mul_comm (2^l.length) 2,Nat.mul_assoc]

private theorem five : ∀i j k:Axis,i≠j → i≠k → j≠k → (outside i j k).length=5:=by
  decide +kernel

def synchronized (f g h : Mark) := ∀x∈V, ((f x ^^ g x) ^^ h x)=false

theorem synchronize (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (r s t:Graph) (f g h:Mark)
    (a:potential i j (diff r s) f) (b:potential i k (diff r t) g)
    (c:potential j k (diff s t) h)
    (u:volume f≤10) (v:volume g≤10) (w:volume h≤10) :
    synchronized f g h := by
  let n:Mark:= fun x=>(f x ^^ g x) ^^ h x
  have inv:∀d∈outside i j k,∀x∈V,n (step x d)=n x:=by
    intro d hd x hx
    have dd:d≠i ∧ d≠j ∧ d≠k:=by simpa [outside,Sites75.member] using hd
    have A:=a x hx d ((memCommon _ _ _).mpr ⟨dd.1,dd.2.1⟩)
    have B:=b x hx d ((memCommon _ _ _).mpr ⟨dd.1,dd.2.2⟩)
    have C:=c x hx d ((memCommon _ _ _).mpr dd.2)
    unfold diff slope at A B C
    have key: ∀p q r f g h F G H:Bool,
      (p ^^ q)=(f ^^ F) → (p ^^ r)=(g ^^ G) → (q ^^ r)=(h ^^ H) →
      ((F ^^ G) ^^ H)=((f ^^ g) ^^ h):=by decide +kernel
    exact key _ _ _ _ _ _ _ _ _ A B C
  obtain ⟨m,hm⟩:=orbitMass (outside i j k) (Sites75.nodup.filter _) (fun x=>(n x).toNat)
    (fun d hd x hx => congrArg Bool.toNat (inv d hd x hx))
  rw [five i j k ij ik jk] at hm
  change volume n=32*m at hm
  have le:volume n≤volume f +volume g+volume h:=by
    unfold volume
    rw [←add,←add]
    apply totalLe
    intro x _
    unfold n
    cases f x <;> cases g x <;> cases h x <;>decide
  have z:volume n=0:=by omega
  intro x hx
  have lower (l:List Nat) (m:Nat) (a:m∈l):m≤l.sum:=by
    induction l with
    | nil=>simp at a
    | cons y l ih=>
      rw [List.sum_cons]
      rcases List.mem_cons.mp a with a|a
      · omega
      · have r:=ih a
        omega
  have ll: (n x).toNat≤volume n:=lower _ _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
  change n x=false
  cases nn:n x
  · rfl
  · simp [nn,z] at ll
def switch (r:Graph) (f:Mark) :Graph := fun n=>
  let a:Axis:= ⟨n%8,by omega⟩
  on r (n/8) a ^^ slope f (n/8) a

theorem onSwitch (r:Graph) (f:Mark) (x:Nat) (a:Axis) :
    on (switch r f) x a=(on r x a ^^ slope f x a):=by
  have m:=a.isLt
  have t:addr x a / 8=min x (step x a):=by unfold addr;omega
  have u:(⟨addr x a %8,by omega⟩:Axis)=a:=by apply Fin.ext;unfold addr;dsimp;omega
  change (on r (addr x a/8) ⟨addr x a%8,_⟩ ^^ slope f (addr x a/8) ⟨addr x a%8,_⟩)=_
  rw [t,u]
  by_cases p:x≤step x a
  · rw [Nat.min_eq_left p]
  · rw [Nat.min_eq_right (by omega),same]
    simp only [slope,twice,Bool.xor_comm]

theorem switchSquare (r:Graph) (f:Mark) (x:Nat) (a b:Axis) :
    even (shape (on (switch r f)) a b x)=even (shape (on r) a b x):=by
  have p:∀a b c d x y u v:Bool,
    even (a ^^ (x ^^ y),b ^^ (u ^^ v),c ^^ (x ^^ u),d ^^ (y ^^ v))=
    even (a,b,c,d):=by decide +kernel
  simp only [shape,onSwitch,slope,commute x b a,p]

theorem oddSwitch (r:Graph) (f:Mark) (o:allOdd r) : allOdd (switch r f):=by
  intro x hx a b n
  rw [switchSquare]
  exact o x hx a b n

theorem switchShore (r:Graph) (f:Mark) (i:Axis) (o:oddShores r i) :
    oddShores (switch r f) i:=by
  intro x hx a b n u v
  rw [switchSquare]
  exact o x hx a b n u v

def colors (f g h u v w:Mark):=∀ x∈V,
  (u x && v x)=false ∧ (u x && w x)=false ∧ (v x && w x)=false ∧
  f x=(u x ^^ v x) ∧ g x=(u x ^^ w x) ∧ h x=(v x ^^ w x)

theorem color (f g h:Mark) (z:synchronized f g h) :
    colors f g h (meet f g) (meet f h) (meet g h):=by
  intro x hx
  have key:=z x hx
  unfold meet
  cases a:f x <;>cases b:g x <;>cases c:h x <;>simp [a,b,c] at *

def fit (H r:Graph) (i:Axis) (u:Mark):=
  ∀x∈V,∀a:Axis,a≠i→ on H x a=(on r x a ^^ slope u x a)

theorem fitOdd (H r:Graph) (i:Axis) (u:Mark) (q:fit H r i u) (o:oddShores r i) :
    oddShores H i:=by
  intro x hx a b n ai bi
  have vx:x∈V:=List.mem_range.mpr hx
  have p:=switchShore r u i o x hx a b n ai bi
  simp only [shape,onSwitch] at p
  simp only [shape,q x vx a ai,q _ (small x b vx) a ai,q x vx b bi,q _ (small x a vx) b bi]
  exact p

theorem agree (r s:Graph) (i j:Axis) (f u v:Mark) (z:potential i j (diff r s) f)
    (eq:∀x∈V,f x=(u x ^^ v x)) (x:Nat) (hx:x∈V) (a:Axis) (ai:a≠i) (aj:a≠j):
    on (switch r u) x a = on (switch s v) x a:=by
  have e:=z x hx a ((memCommon i j a).mpr ⟨ai,aj⟩)
  simp only [diff,slope,eq x hx,eq _ (small x a hx)] at e
  simp only [onSwitch,slope]
  have key:∀r s u v U W:Bool, (r ^^ s)=((u ^^ v) ^^ (U ^^ W)) →
     (r ^^ (u ^^ U))=(s ^^ (v ^^ W)):=by decide +kernel
  exact key _ _ _ _ _ _ e

theorem assemble (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (r s t:Graph) (f g h u v w:Mark)
    (a:potential i j (diff r s) f) (b:potential i k (diff r t) g)
    (c:potential j k (diff s t) h) (z:colors f g h u v w)
    (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k) :
    ∃H,allOdd H ∧ fit H r i u ∧ fit H s j v ∧ fit H t k w :=by
  let H:=stitch (switch r u) (switch s v) j (fun _=>false)
  have e(x:Nat)(d:Axis):on H x d=if d=j then on (switch r u) x d else on (switch s v) x d:=by
    simp [H,stitched,joined,slope]
  have R:fit H r i u:=by
    intro x hx d di
    rw [e,←onSwitch]
    by_cases dj:d=j
    · rw [if_pos dj]
    · rw [if_neg dj]
      exact (agree r s i j f u v a (fun x h=>(z x h).2.2.2.1) x hx d di dj).symm
  have S:fit H s j v:=by
    intro x _ d dj
    rw [e,if_neg dj,onSwitch]
  have T:fit H t k w:=by
    intro x hx d dk
    rw [e,←onSwitch]
    by_cases dj:d=j
    · rw [if_pos dj]
      exact agree r t i k g u w b (fun x h=>(z x h).2.2.2.2.1) x hx d (dj ▸ Ne.symm ij) dk
    · rw [if_neg dj]
      exact agree s t j k h v w c (fun x h=>(z x h).2.2.2.2.2) x hx d dj dk
  refine ⟨H,?_,R,S,T⟩
  intro x hx d l dl
  have vx:x<256:=List.mem_range.mp hx
  by_cases hi:d≠i ∧ l≠i
  · exact fitOdd _ _ _ _ R ro x vx d l dl hi.1 hi.2
  by_cases hj:d≠j ∧ l≠j
  · exact fitOdd _ _ _ _ S so x vx d l dl hj.1 hj.2
  have dk:d≠k:=by
    intro q
    have li:l=i:=Classical.byContradiction (fun ne=>hi ⟨q ▸ Ne.symm ik,ne⟩)
    exact hj ⟨q ▸ Ne.symm jk,li ▸ ij⟩
  have lk:l≠k:=by
    intro q
    have di:d=i:=Classical.byContradiction (fun ne=>hi ⟨ne,q ▸ Ne.symm ik⟩)
    exact hj ⟨di ▸ ij,q ▸ Ne.symm jk⟩
  exact fitOdd _ _ _ _ T to' x vx d l dl dk lk

theorem gauge (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (r s t:Graph) (f g h:Mark)
    (a:potential i j (diff r s) f) (b:potential i k (diff r t) g)
    (c:potential j k (diff s t) h)
    (u:volume f≤10) (v:volume g≤10) (w:volume h≤10)
    (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k) :
    colors f g h (meet f g) (meet f h) (meet g h) ∧
    ∃H,allOdd H ∧ fit H r i (meet f g) ∧ fit H s j (meet f h) ∧ fit H t k (meet g h) :=by
  have d:=color f g h (synchronize i j k ij ik jk r s t f g h a b c u v w)
  exact ⟨d,assemble i j k ij ik jk r s t f g h _ _ _ a b c d ro so to'⟩
end Pivot79
end

-- phase79/Budget79.lean
section
namespace Budget79
open Core75 Fold75 Degree75 Shared78 Inside79 Charge79
open Pivot79 (switch onSwitch)
set_option maxRecDepth 4800
set_option maxHeartbeats 1250000
def matched (r H:Graph)(p:Mark)(i:Axis):=∀x∈V,∀a,a≠i→on r x a=on (switch H p) x a
theorem cost (g H:Graph)(p:Mark)(a:Axis)(x:Nat):
    D g (switch H p) a x=move (diff g H x a) (p x) (p (step x a)):=by
  simp [D,diff,move,onSwitch,slope,Bool.xor_assoc]
theorem limit (g H r:Graph)(p:Mark)(i a:Axis)(x:Nat)(hx:x∈V)(r0:matched r H p i):
    (if decide (a=i) then 0 else D g (switch H p) a x)≤D g r a x:=by
  by_cases p:a=i
  · simp [p]
  simp [p,D,diff,r0 x hx a p]
theorem tally (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(col:∀x∈V,exclusive (p x) (q x) (w x))
    (r0:matched r H p i)(s0:matched s H q j)(t0:matched t H w k)
    (a:Axis)(x:Nat)(hx:x∈V):
    let m:=unite p q w
    let T:=D g r a x+D g s a x+D g t a x
    D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      ≤ 2*T+2*twiceIn m a x+2*K m i j k a x ∧
    2*D g H a x+2*N m a x≤2*T+4*twiceIn m a x+2*K m i j k a x:=by
  have ex:exclusive (decide (a=i)) (decide (a=j)) (decide (a=k)):=by
    by_cases u:a=i
    · simp [exclusive,u,ij,ik]
    by_cases v:a=j
    · simp [exclusive,v,Ne.symm ij,jk]
    by_cases y:a=k
    · simp [exclusive,y,Ne.symm ik,Ne.symm jk]
    simp [exclusive,u,v,y]
  let m:=unite p q w
  have key:(if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0)=K m i j k a x:=by
    simp [K,or_assoc]
  have e:=edge _ _ _ _ _ _ _ _ _ (diff g H x a) (col x hx) (col _ (small x a hx)) ex
  dsimp only at e
  rw [←cost,←cost,←cost] at e
  let B:=(if decide (a=i) then 0 else D g (switch H p) a x)+
         (if decide (a=j) then 0 else D g (switch H q) a x)+
         (if decide (a=k) then 0 else D g (switch H w) a x)
  let z:=if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0
  change D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      ≤ 2*B+2*twiceIn m a x+2*z ∧
    2*D g H a x+2*N m a x≤2*B+4*twiceIn m a x+2*z at e
  have h:B≤D g r a x+D g s a x+D g t a x:=Nat.add_le_add
    (Nat.add_le_add (limit g H r p i a x hx r0) (limit g H s q j a x hx s0))
    (limit g H t w k a x hx t0)
  unfold z at e;rw [key] at e;unfold m at e
  dsimp only;omega
theorem total (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(col:∀x∈V,exclusive (p x) (q x) (w x))
    (r0:matched r H p i)(s0:matched s H q j)(t0:matched t H w k)
    (size:volume (unite p q w)≤32):
    let n:=volume (unite p q w)
    let L:=distance g r+distance g s+distance g t
    distance g H+distance g (switch H p)+distance g (switch H q)+distance g (switch H w)+2*n
      ≤ 2*L+2*Gauge78.E n ∧
    distance g H+5*n≤L+2*Gauge78.E n:=by
  have v:=tally g H r s t p q w i j k ij ik jk col r0 s0 t0
  have a:=Charge79.le _ _ (fun a x hx=>(v a x hx).1)
  have b:=Charge79.le _ _ (fun a x hx=>(v a x hx).2)
  simp only [plus,Charge79.times,totalD,totalN] at a b
  have c:=totalI _ size
  have d:=totalK (unite p q w) i j k
  dsimp only;omega
end Budget79
end

-- phase79/Positive79.lean
section
namespace Positive79
open Core75 Fold75 Bound75 Repair75 Shared78 Charge79 Inside79 Gauge78
open Pivot79 (colors switch fit)
set_option maxRecDepth 5400
set_option maxHeartbeats 950000
theorem recover (H r:Graph)(p:Mark)(i:Axis)(h:fit H r i p):Budget79.matched r H p i:=by
  intro x hx a ne
  rw [Pivot79.onSwitch,h x hx a ne]
  cases on r x a <;>cases slope p x a <;>decide
theorem count (u v w p q b:Mark)(h:colors u v w p q b):
    (∀x∈V,exclusive (p x) (q x) (b x)) ∧
    2*volume (unite p q b)=volume u+volume v+volume w:=by
  have test:∀a b c:Bool,(a && b)=false →(a && c)=false→(b && c)=false →
       exclusive a b c ∧ 2*(a||b||c).toNat=(a^^b).toNat+(a^^c).toNat+(b^^c).toNat:=by decide +kernel
  have aux(x:Nat)(hx:x∈V):exclusive (p x) (q x) (b x) ∧
      2*(unite p q b x).toNat=(u x).toNat+(v x).toNat+(w x).toNat:=by
    obtain ⟨a,b',c,d,e,f⟩:=h x hx
    rw [d,e,f];exact test _ _ _ a b' c
  refine ⟨fun x hx=>(aux x hx).1,?_⟩
  have eq:=totalCong V _ _ (fun x hx=>(aux x hx).2)
  rw [scale,add,add] at eq
  exact eq
structure Data (i j k:Axis)(g r s t H:Graph)(p q w:Mark) : Prop where
  odd:allOdd H
  ex:∀x∈V,exclusive (p x) (q x) (w x)
  fit1:fit H r i p
  fit2:fit H s j q
  fit3:fit H t k w
  cap:volume (unite p q w)≤15
  localCost:3*volume (unite p q w)≤distance g r+distance g s+distance g t
  first:distance g H+distance g (switch H p)+distance g (switch H q)+distance g (switch H w)+
      2*volume (unite p q w)≤2*(distance g r+distance g s+distance g t)+2*E (volume (unite p q w))
  second:distance g H+5*volume (unite p q w)≤distance g r+distance g s+distance g t+
      2*E (volume (unite p q w))
theorem data (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (short1:part (common i j) (diff r s)≤31)
    (short2:part (common i k) (diff r t)≤31)
    (short3:part (common j k) (diff s t)≤31):
    ∃H p q w,Data i j k g r s t H p q w:=by
  obtain ⟨u,a1,b1,c1⟩:=Cut79.choose _ _ ij r s ro so short1
  obtain ⟨v,a2,b2,c2⟩:=Cut79.choose _ _ ik r t ro to' short2
  obtain ⟨w,a3,b3,c3⟩:=Cut79.choose _ _ jk s t so to' short3
  obtain ⟨col,H,o,x,y,z⟩:=Pivot79.gauge i j k ij ik jk r s t u v w a1 a2 a3 b1 b2 b3 ro so to'
  obtain ⟨e,f⟩:=count _ _ _ _ _ _ col
  have l:=Cut79.bound _ _ ij g r s
  have m:=Cut79.bound _ _ ik g r t
  have n:=Cut79.bound _ _ jk g s t
  obtain ⟨c,d⟩:=Budget79.total g H r s t _ _ _ i j k ij ik jk e (recover _ _ _ _ x)
     (recover _ _ _ _ y) (recover _ _ _ _ z) (by omega)
  exact ⟨H,_,_,_,o,e,x,y,z,by omega,by omega,c,d⟩
theorem compare (n:Nat)(cap:n≤15):E n≤n ∨ 2*E n+16≤5*n:=by
  have test:∀u:Fin 16,E u.val≤u.val ∨ 2*E u.val+16≤5*u.val:=by decide +kernel
  exact test ⟨n,by omega⟩
theorem bound (i j k:Axis)(g r s t H:Graph)(p q w:Mark)
    (d:Data i j k g r s t H p q w)(tau:Nat)(low:∀h,allOdd h→tau≤distance g h):
    min (2*tau) (tau+16)≤distance g r+distance g s+distance g t:=by
  have a:=low H d.odd
  have b:=low _ (Pivot79.oddSwitch H p d.odd)
  have c:=low _ (Pivot79.oddSwitch H q d.odd)
  have e:=low _ (Pivot79.oddSwitch H w d.odd)
  have v:=compare _ d.cap
  have f:=d.first
  have h:=d.second
  omega
end Positive79
end

-- phase79/gauge/Zero79.lean
section
namespace Zero79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
open Join78 (mass massSum diffCount)
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- Two graphs differing in parity on every ij square differ on at least 64 physical edges. -/
theorem opposite (i j:Axis) (ij:i≠j) (r s:Graph)
    (u:∀x∈V,even (shape (on r) i j x)=true)
    (v:∀x∈V,even (shape (on s) i j x)=false) : 64≤distance r s:=by
  have key:∀a b c d x y w z:Bool,even (a,b,c,d)=true → even (x,y,w,z)=false →
      1≤mass (a^^x,b^^y,c^^w,d^^z):=by decide +kernel
  have q(x:Nat)(h:x∈V):1≤mass (shape (diff r s) i j x):=
    key _ _ _ _ _ _ _ _ (u x h) (v x h)
  have ll:=totalLe V _ _ q
  rw [const,vLen] at ll
  change 256*1≤census (diff r s) i j mass at ll
  rw [massSum] at ll
  have ss:=Common78.split i j ij (dir (diff r s))
  rw [diffCount] at ss
  omega

/-- The other costs may sum to as much as 63. -/
theorem oriented (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (h0:distance g r=0) (order:distance g s≤distance g t)
    (sum63:distance g s+distance g t≤63) :
    ∃H,allOdd H ∧ distance g H≤distance g s:=by
  have ji:=Ne.symm ij
  have z:=Cut79.bound j i ji g s r
  obtain ⟨f,hf,_,cut⟩:=Cut79.choose j i ji s r so ro (by omega)
  let H:=stitch s r i f
  have len:distance g H≤distance g s:=by
    have fst:=triangle s r g (common j i)
    have snd:=BaseTri78.parts j i ji g r
    have thd:=cost g s r j i f
    unfold H
    omega
  obtain ⟨a,b⟩:=shores s r j i f hf so ro
  rcases uniform H i j ij b a with odd|evenH
  · exact ⟨H,odd,len⟩
  · have h:=opposite i j ij H t evenH
      (fun x hx=>to' x (List.mem_range.mp hx) i j ij ik jk)
    have l:=triangle H t g axes
    simp only [distEq] at l
    omega

theorem stronger (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (h0:distance g r=0) (sum63:distance g s+distance g t≤63) :
    ∃H,allOdd H ∧ distance g H≤min (distance g s) (distance g t):=by
  rcases Nat.le_total (distance g s) (distance g t) with h|h
  · rw [Nat.min_eq_left h]
    exact oriented i j k ij ik jk g r s t ro so to' h0 h sum63
  · rw [Nat.min_eq_right h]
    exact oriented i k j ik ij (Ne.symm jk) g r t s ro to' so h0 h (by omega)

theorem short (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (h0:distance g r=0) (sum32:distance g s+distance g t≤32) :
    ∃H,allOdd H ∧ 2*distance g H≤distance g s+distance g t:=by
  obtain ⟨H,u,v⟩:=stronger i j k ij ik jk g r s t ro so to' h0 (by omega)
  exact ⟨H,u,by omega⟩
end Zero79
end

-- phase79/gauge/One79.lean
section
namespace One79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- Discard the larger of the two shared edit sets in stitching. -/
theorem oriented (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (small:part (common i j) (diff r s)≤31)
    (total:distance g r+distance g s+distance g t<64)
    (order:part (common i j) (diff g s)≤part (common i j) (diff g r)) :
    ∃H,allOdd H ∧ distance g H≤distance g r+distance g s:=by
  obtain ⟨f,hf,_,cut⟩:=Cut79.choose i j ij r s ro so small
  let H:=stitch r s j f
  have len:distance g H≤distance g r+distance g s:=by
    have fst:=triangle r s g (common i j)
    have snd:=cost g r s i j f
    unfold H
    omega
  obtain ⟨a,b⟩:=shores r s i j f hf ro so
  rcases uniform H i j ij a b with odd|evenH
  · exact ⟨H,odd,len⟩
  · have h:=Zero79.opposite i j ij H t evenH
      (fun x hx=>to' x (List.mem_range.mp hx) i j ij ik jk)
    have l:=triangle H t g axes
    simp only [distEq] at l
    omega

theorem cheaper (i j k:Axis) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (g r s t:Graph) (ro:oddShores r i) (so:oddShores s j) (to':oddShores t k)
    (small:part (common i j) (diff r s)≤31)
    (total:distance g r+distance g s+distance g t<64) :
    ∃H,allOdd H ∧ distance g H≤distance g r+distance g s:=by
  rcases Nat.le_total (part (common i j) (diff g s)) (part (common i j) (diff g r)) with h|h
  · exact oriented i j k ij ik jk g r s t ro so to' small total h
  · have rev:diff s r=diff r s:=by funext x a;exact Bool.xor_comm _ _
    have small':part (common j i) (diff s r)≤31:=by rw [commC,rev];exact small
    rw [commC i j] at h
    obtain ⟨H,o,z⟩:= oriented j i k (Ne.symm ij) jk ik g s r t so ro to' small' (by omega) h
    exact ⟨H,o,by omega⟩
end One79
end

-- phase79/Threshold79.lean
section
namespace Threshold79
open Core75 Bound75 Shared78
set_option maxHeartbeats 800000
set_option maxRecDepth 4100
theorem triple (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (tau:Nat)(low:∀h,allOdd h→tau≤distance g h):
    min (min (2*tau) (tau+16)) 48 ≤ distance g r+distance g s+distance g t:=by
  by_cases high:48≤distance g r+distance g s+distance g t
  · omega
  have a:=Cut79.bound i j ij g r s
  have b:=Cut79.bound i k ik g r t
  have c:=Cut79.bound j k jk g s t
  by_cases p:16≤distance g r
  · obtain ⟨H,h,v⟩:=One79.cheaper j k i jk (Ne.symm ij) (Ne.symm ik) g s t r so to' ro (by omega) (by omega)
    have l:=low H h;omega
  by_cases q:16≤distance g s
  · obtain ⟨H,h,v⟩:=One79.cheaper i k j ik ij (Ne.symm jk) g r t s ro to' so (by omega) (by omega)
    have l:=low H h;omega
  by_cases u:16≤distance g t
  · obtain ⟨H,h,v⟩:=One79.cheaper i j k ij ik jk g r s t ro so to' (by omega) (by omega)
    have l:=low H h;omega
  obtain ⟨H,x,y,z,v⟩:=Positive79.data i j k ij ik jk g r s t ro so to' (by omega) (by omega) (by omega)
  have l:=Positive79.bound i j k g r s t H x y z v tau low
  omega
theorem sharp (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (tau:Nat)(low:∀h,allOdd h→tau≤distance g h):
    min (2*tau) 33 ≤ distance g r+distance g s+distance g t:=by
  have v:=triple i j k ij ik jk g r s t ro so to' tau low
  omega
theorem half (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (small:distance g r+distance g s+distance g t≤32):
    ∃H,allOdd H ∧ 2*distance g H≤distance g r+distance g s+distance g t:=by
  apply Classical.byContradiction
  intro bad
  let L:=distance g r+distance g s+distance g t
  have low(h:Graph)(ho:allOdd h):L/2+1≤distance g h:=by
    have a:¬2*distance g h≤L:=fun z=>bad ⟨h,ho,z⟩
    omega
  have v:=sharp i j k ij ik jk g r s t ro so to' (L/2+1) low
  unfold L at v
  omega
theorem thirty (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (low:∀h,allOdd h→15≤distance g h):
    30≤distance g r+distance g s+distance g t:=
  sharp i j k ij ik jk g r s t ro so to' 15 low
end Threshold79
end

-- phase79/Tight79.lean
section
namespace Tight79
open Core75 Bound75 Shared78 Gauge78 Charge79 Inside79
open Pivot79 (switch)
set_option maxRecDepth 4600
set_option maxHeartbeats 900000
theorem small (n:Nat)(h:n≤15)(a:n≤E n)(b:5*n≤15+2*E n):
    (n=0 ∨ n=4 ∨ n=5) ∧ E n=n:=by
  have k:∀u:Fin 16,u.val≤E u.val→5*u.val≤15+2*E u.val →
      (u.val=0 ∨ u.val=4 ∨ u.val=5) ∧ E u.val=u.val:=by decide +kernel
  exact k ⟨n,by omega⟩ a b
structure Precise (i j k:Axis)(g r s t H:Graph)(p q w:Mark):Prop extends
    Positive79.Data i j k g r s t H p q w where
  shapes:let n:=volume (unite p q w);n=0 ∨ n=4 ∨ n=5
  internal:sum (twiceIn (unite p q w))=2*volume (unite p q w)
  h0:distance g H=15
  h1:distance g (switch H p)=15
  h2:distance g (switch H q)=15
  h3:distance g (switch H w)=15
theorem equality (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (low:∀h,allOdd h→15≤distance g h)
    (tie:distance g r+distance g s+distance g t=30):
    ∃H p q w,Precise i j k g r s t H p q w:=by
  have a:=Cut79.bound i j ij g r s
  have b:=Cut79.bound i k ik g r t
  have c:=Cut79.bound j k jk g s t
  obtain ⟨H,p,q,w,d⟩:=Positive79.data i j k ij ik jk g r s t ro so to' (by omega) (by omega) (by omega)
  have B:=low H d.odd
  have C:=low _ (Pivot79.oddSwitch H p d.odd)
  have F:=low _ (Pivot79.oddSwitch H q d.odd)
  have G:=low _ (Pivot79.oddSwitch H w d.odd)
  have x:=d.first
  have y:=d.second
  obtain ⟨sh,same⟩:=small _ d.cap (by omega) (by omega)
  refine ⟨H,p,q,w,d,sh,?_,by omega,by omega,by omega,by omega⟩
  have v:=Budget79.tally g H r s t p q w i j k ij ik jk d.ex (Positive79.recover _ _ _ _ d.fit1)
    (Positive79.recover _ _ _ _ d.fit2) (Positive79.recover _ _ _ _ d.fit3)
  have z:=Charge79.le _ _ (fun a x hx=>(v a x hx).1)
  simp only [plus,Charge79.times,totalD,totalN] at z
  have cap:=d.cap
  have e:=totalI (unite p q w) (by omega)
  have f:=totalK (unite p q w) i j k
  omega
end Tight79
end

-- phase79/Fine79.lean
section
namespace Fine79
open Core75 Bound75 Shared78 Inside79 Charge79
open Pivot79 (switch)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6000
theorem saturated (l:List α)(f h:α→Nat)(pt:∀x∈l,f x≤h x)
    (eq:total l h≤total l f):∀x∈l,f x=h x:=by
  induction l with
  | nil=>simp
  | cons a l ih=>
    have e:=pt a (by simp)
    have q:∀x∈l,f x≤h x:=fun x hx=>pt x (List.mem_cons_of_mem _ hx)
    have w:=totalLe _ _ _ q
    change h a+total l h≤f a+total l f at eq
    intro x m
    rcases List.mem_cons.mp m with m|m
    · subst x;omega
    exact ih q (by omega) x m
theorem points (f h:Axis→Nat→Nat)(pt:∀a x,x∈V→f a x≤h a x)
    (eq:sum h≤sum f)(a:Axis)(x:Nat)(hx:x∈V):f a x=h a x:=by
  have q:=saturated axes _ _ (fun a _=>totalLe V _ _ (pt a)) eq a (Sites75.member a)
  exact saturated V _ _ (pt a) (Nat.le_of_eq q.symm) x hx
theorem exact (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(d:Tight79.Precise i j k g r s t H p q w)
    (tie:distance g r+distance g s+distance g t=30)
    (a:Axis)(x:Nat)(hx:x∈V):
    let m:=unite p q w
    let T:=D g r a x+D g s a x+D g t a x
    D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      = 2*T+2*twiceIn m a x+2*K m i j k a x:=by
  have v:=Budget79.tally g H r s t p q w i j k ij ik jk d.ex (Positive79.recover _ _ _ _ d.fit1)
    (Positive79.recover _ _ _ _ d.fit2) (Positive79.recover _ _ _ _ d.fit3)
  refine points _ _ (fun a x hx=>(v a x hx).1) ?_ a x hx
  simp only [plus,Charge79.times,totalD,totalN,d.h0,d.h1,d.h2,d.h3,d.internal]
  have f:=totalK (unite p q w) i j k
  omega
theorem role : ∀x y z u v w a b c d:Bool,
    exclusive x y z → exclusive u v w → exclusive a b c →
    let l:=x || y || z
    let r:=u || v || w
    let n:=l.toNat+r.toNat
    let e:=(l && r).toNat
    let k:=if a || b || c then n else 0
    let X:=move d x u
    let Y:=move d y v
    let Z:=move d z w
    let h:=(if a then 0 else X)+(if b then 0 else Y)+(if c then 0 else Z)
    2*h+2*e+2*k≤d.toNat+X+Y+Z+n →
      (a=false ∧ b=false ∧ c=false →
         (n=0 → d=false) ∧ (n=2 → d=((x^^u)||(y^^v)||(z^^w)))) ∧
      (a=true ∨ b=true ∨ c=true → n≤1 ∧
         (n=1 → d=(!( (a && (x^^u)) || (b && (y^^v)) || (c && (z^^w)) )))):=by decide +kernel
theorem localRule (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(d:Tight79.Precise i j k g r s t H p q w)
    (tie:distance g r+distance g s+distance g t=30)
    (a:Axis)(x:Nat)(hx:x∈V):
    let m:=unite p q w
    let n:=N m a x
    let b:=diff g H x a
    (a≠i ∧ a≠j ∧ a≠k → (n=0 → b=false) ∧ (n=2 → b=(slope p x a||slope q x a||slope w x a))) ∧
    (a=i ∨ a=j ∨ a=k → n≤1 ∧
      (n=1 → b=(!( (decide (a=i) && slope p x a) ||
                   (decide (a=j) && slope q x a) || (decide (a=k) && slope w x a) )))):=by
  have r0:=Positive79.recover _ _ _ _ d.fit1
  have s0:=Positive79.recover _ _ _ _ d.fit2
  have t0:=Positive79.recover _ _ _ _ d.fit3
  have ex:exclusive (decide (a=i)) (decide (a=j)) (decide (a=k)):=by
    by_cases u:a=i
    · simp [exclusive,u,ij,ik]
    by_cases v:a=j
    · simp [exclusive,v,Ne.symm ij,jk]
    by_cases y:a=k
    · simp [exclusive,y,Ne.symm ik,Ne.symm jk]
    simp [exclusive,u,v,y]
  let m:=unite p q w
  have key:(if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0)=K m i j k a x:=by
    simp [K,or_assoc]
  have e:=role _ _ _ _ _ _ _ _ _ (diff g H x a) (d.ex x hx) (d.ex _ (small x a hx)) ex
  dsimp only at e
  rw [←Budget79.cost,←Budget79.cost,←Budget79.cost] at e
  let B:=(if decide (a=i) then 0 else D g (switch H p) a x)+
         (if decide (a=j) then 0 else D g (switch H q) a x)+
         (if decide (a=k) then 0 else D g (switch H w) a x)
  let z:=if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0
  have h:B≤D g r a x+D g s a x+D g t a x:=Nat.add_le_add
    (Nat.add_le_add (Budget79.limit g H r p i a x hx r0) (Budget79.limit g H s q j a x hx s0))
    (Budget79.limit g H t w k a x hx t0)
  have z0:=exact g H r s t p q w i j k ij ik jk d tie a x hx
  dsimp only at z0
  have rev:2*B+2*twiceIn m a x+2*z ≤
      D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x:=by
    unfold z;rw [key];unfold m;omega
  have fin:=e rev
  constructor
  · intro h
    exact fin.1 ⟨by simp [h.1],by simp [h.2.1],by simp [h.2.2]⟩
  · intro h
    exact fin.2 (by simpa only [decide_eq_true_eq] using h)
end Fine79
end

-- phase79/Slot79.lean
section
namespace Slot79
open Core75 Fold75 Bound75 Repair75 Shared78 Inside79 Charge79
open Pivot79 (switch)
set_option maxHeartbeats 900000
set_option maxRecDepth 4300
def edits (g H:Graph)(i:Axis):=total V (D g H i)
def distant (g H:Graph)(m:Mark)(i:Axis)(x:Nat):=if N m i x=0 then D g H i x else 0
def rule (g H:Graph)(m p:Mark)(i:Axis):=∀x∈V, N m i x≤1 ∧
    (N m i x=1 → diff g H x i=(!slope p x i))
theorem slot (g H:Graph)(m p:Mark)(i:Axis)(sub:∀x∈V,p x=true→m x=true)
    (r:rule g H m p i):
    edits g (switch H p) i=2*volume m+total V (distant g H m i) ∧
    edits g H i+2*volume p=edits g (switch H p) i:=by
  have test:∀u v a b d:Bool,(a=true→u=true)→(b=true→v=true)→
      let n:=u.toNat+v.toNat
      n≤1 → (n=1 → d=(!(a^^b))) →
      move d a b=n+(if n=0 then d.toNat else 0) ∧
      d.toNat+(a.toNat+b.toNat)=move d a b:=by decide +kernel
  have z(x:Nat)(hx:x∈V):D g (switch H p) i x=N m i x+distant g H m i x ∧
      D g H i x+N p i x=D g (switch H p) i x:=by
    rw [Budget79.cost]
    exact test _ _ _ _ _ (sub x hx) (sub _ (small x i hx)) (r x hx).1 (r x hx).2
  have a:=totalCong V _ _ (fun x hx=>(z x hx).1)
  have b:=totalCong V _ _ (fun x hx=>(z x hx).2)
  simp only [add,both] at a b
  exact ⟨a,b⟩
theorem horizontal (g r H:Graph)(p:Mark)(i:Axis)
    (match0:Pivot79.fit H r i p)(keep:agrees g r i):
    2*distance g r+edits g (switch H p) i=2*distance g (switch H p):=by
  have k:=Positive79.recover H r p i match0
  have q(a:Axis):edits g r a+(if a=i then edits g (switch H p) a else 0)=edits g (switch H p) a:=by
    by_cases same:a=i
    · subst a
      have z:edits g r i=0:=by
        unfold edits;rw [totalCong V _ (fun _=>0) (by intro x hx;simp [D,diff,keep x hx]),const];omega
      simp [z]
    rw [if_neg same,Nat.add_zero]
    apply totalCong;intro x hx
    simp only [D,diff,k x hx a same]
  have v:=totalCong axes _ _ (fun a _=>q a)
  rw [add,pick _ Sites75.nodup,if_pos (Sites75.member i)] at v
  change sum (D g r)+edits g (switch H p) i=sum (D g (switch H p)) at v
  rw [totalD,totalD] at v
  exact v
theorem fullCost (g r H:Graph)(m p:Mark)(i:Axis)
    (match0:Pivot79.fit H r i p)(keep:agrees g r i)(eq:distance g (switch H p)=15)
    (sub:∀x∈V,p x=true→m x=true)(rd:rule g H m p i):
    distance g r+volume m≤15 ∧ 2*distance g r+2*volume p+edits g H i=30:=by
  have z:=slot g H m p i sub rd
  have h:=horizontal g r H p i match0 keep
  omega
end Slot79
end

-- phase79/gauge/Large79.lean
section
namespace Large79
open Shared78 Core75 Fold75 Degree75 Bound75 Repair75 Boundary78 Orbit78
set_option maxRecDepth 7000
set_option maxHeartbeats 2500000

theorem endpoint (a b:Nat) (lo:22≤a+b) (hi:a+b≤32):
    (16-Price78.p 5 a)+(16-Price78.p 5 b)≤(a-b)+(b-a):=by
  have table:∀x y:Fin 33,22≤x.val+y.val → x.val+y.val≤32 →
      (16-Price78.p 5 x.val)+(16-Price78.p 5 y.val)≤(x.val-y.val)+(y.val-x.val):=by
    decide +kernel
  exact table ⟨a,by omega⟩ ⟨b,by omega⟩ lo hi

abbrev Ledger:=Axis→Nat→Nat
def T (l:List Axis) (w:Ledger) (x:Nat):=total l (fun d=>w d x)
def bill (w:Ledger)(a:Axis):=total V (w a)
def heat (l:List Axis)(w:Ledger)(x:Nat):=walk l (T l w) x
def paid (l:List Axis)(w:Ledger)(a:Axis):= ∃x∈V,
    (32-heat l w x)+(32-heat l w (step x a))≤ bill w a

private theorem localMono (l:List Axis)(f g:Nat→Nat)(p:∀x∈V,f x≤g x)(x:Nat)(hx:x∈V):
    walk l f x≤walk l g x:=by
  induction l generalizing x with
  | nil=>exact p x hx
  | cons d l ih=>exact Nat.add_le_add (ih x hx) (ih _ (small x d hx))

theorem payment (l:List Axis)(w:Ledger)(a:Axis)(f:Nat→Bool)
    (nd:(a::l).Nodup) (five:l.length=5)
    (cover:∀x∈V,∀d∈a::l,(slope f x d).toNat≤w d x)
    (x:Nat)(hx:x∈V) (lo:22≤ct (a::l) f x) (hi:ct (a::l) f x≤32) : paid l w a:=by
  have here(y:Nat)(hy:y∈V):2*Price78.p 5 (ct l f y)≤heat l w y:=by
    have b:=lower l f (by omega) y
    rw [five] at b
    exact Nat.le_trans b (localMono l _ _ (fun x h=>totalLe _ _ _ (fun d hd=>cover x h d (List.mem_cons_of_mem _ hd))) y hy)
  have u:=here x hx
  have v:=here _ (small x a hx)
  have budget:=limited (a::l) nd x hx (fun y=>(slope f y a).toNat)
  rw [walk,symmetric] at budget
  have wbound:total V (fun y=>(slope f y a).toNat)≤bill w a:=
    totalLe _ _ _ (fun y h=>cover y h a (by simp))
  have p:=Boundary78.gap l f a x
  have q:=Boundary78.gap l f a (step x a)
  rw [twice,symmetric] at q
  have p5:=endpoint (ct l f x) (ct l f (step x a)) lo hi
  exact ⟨x,hx,by omega⟩

abbrev Tag:=Bool×Bool×Bool
def tag (i j k:Axis)(x:Nat):Tag:=(x.testBit i.val,x.testBit j.val,x.testBit k.val)
def piece (z:Nat→Tag)(a:Tag)(f:Nat→Nat)(x:Nat):=if z x=a then f x else 0
def weight (z:Nat→Tag)(f:Nat→Nat)(a:Tag):=total V (piece z a f)
theorem region (l:List Axis)(nd:l.Nodup)(z:Nat→Tag)(f:Nat→Nat)
    (constant:∀a∈l,∀x,z (step x a)=z x)(x:Nat)(hx:x∈V):
    walk l f x≤weight z f (z x):=by
  have key (ls:List Axis)(sub:∀a∈ls,a∈l)(y:Nat):walk ls (piece z (z y) f) y=walk ls f y:=by
    induction ls generalizing y with
    | nil=>simp [walk,piece]
    | cons b v ih=>
      have aux:=ih (fun a h=>sub a (List.mem_cons_of_mem _ h))
      have e:=constant b (sub _ (by simp)) y
      have t:=aux (step y b)
      rw [e] at t
      rw [walk,walk,aux,t]
  rw [←key l (fun _ h=>h) x]
  exact limited l nd x hx _

theorem four (z:Nat→Tag)(f:Nat→Nat)(a b c d:Tag)
    (ab:a≠b)(ac:a≠c)(ad:a≠d)(bc:b≠c)(bd:b≠d)(cd:c≠d):
    weight z f a+weight z f b+weight z f c+weight z f d≤total V f:=by
  unfold weight
  rw [←add,←add,←add]
  apply totalLe
  intro y _
  unfold piece
  by_cases A:z y=a
  · simp [A,ab,ac,ad]
  rw [if_neg A]
  by_cases B:z y=b
  · simp [B,bc,bd]
  rw [if_neg B]
  by_cases C:z y=c
  · simp [C,cd]
  rw [if_neg C]
  split <;>omega

theorem full (l:List Axis)(perm:l.Perm axes)(f:Nat→Nat)(x:Nat)(hx:x∈V):
    walk l f x=total V f:=by
  have sz:l.length=8:=perm.length_eq
  have ac(y:Nat)(hy:y∈V):walk l f y=walk l f 0:=by
    induction y using Nat.strongRecOn with
    | ind n ih=>
      rcases descent ⟨n,List.mem_range.mp hy⟩ with e|⟨a,v⟩
      · change n=0 at e;subst n;rfl
      · have z:=invariant l f n a (perm.mem_iff.mpr (Sites75.member a))
        exact z.symm.trans (ih _ v (small _ a hy))
  have q:=totalCong V (walk l f) (fun _=>walk l f 0) ac
  rw [times,sz,const,vLen,ac x hx] at *
  omega

theorem regions (l:List Axis)(w:Ledger)(i j k:Axis)(perm:(i::j::k::l).Perm axes)
    (x:Nat)(hx:x∈V):
    walk [i,j,k] (heat l w) x=total V (T l w):=
  full (i::j::k::l) perm (T l w) x hx

theorem reordering {l m:List Axis}(p:l.Perm m)(f:Axis→Nat):
    total l f=total m f:=by
  induction p with
  | nil=>rfl
  | cons a _ ih=>exact congrArg (fun n=>f a+n) ih
  | swap a b l=>simp [total];omega
  | trans _ _ p q=>exact p.trans q

theorem directions (w:Ledger)(i j k:Axis)(l:List Axis)(perm:(i::j::k::l).Perm axes):
    total V (T l w)+bill w i+bill w j+bill w k=total axes (bill w):=by
  have z:=reordering perm (bill w)
  change bill w i+(bill w j+(bill w k+total l (bill w)))=total axes (bill w) at z
  have q:total V (T l w)=total l (bill w):=swapTotals V l (fun x d=>w d x)
  omega
theorem belowHeat (l:List Axis)(w:Ledger)(f:Nat→Bool)
    (cover:∀x∈V,∀d∈l,(slope f x d).toNat≤w d x)(x:Nat)(hx:x∈V):
    bd l f x≤heat l w x:=
  localMono l _ _ (fun x h=>totalLe _ _ _ (cover x h)) x hx

theorem belowLine (l:List Axis)(w:Ledger)(d:Axis)(f:Nat→Bool)
    (cover:∀x∈V,(slope f x d).toNat≤w d x)(x:Nat)(hx:x∈V):
    walk l (fun y=>(slope f y d).toNat) x≤walk l (w d) x:=
  localMono l _ _ cover x hx

theorem splitAxes : ∀i j k:Axis, i≠j → i≠k → j≠k →
    let l:=Pivot79.outside i j k
    (k::l).Perm (common i j) ∧ (j::l).Perm (common i k) ∧
    (i::l).Perm (common j k) ∧ (i::j::k::l).Perm axes:=by
  decide +kernel
end Large79
end

-- phase79/Rigidity79.lean
section
namespace Rigidity79
open Core75 Fold75 Bound75 Repair75 Shared78 Inside79 Charge79 Slot79
open Pivot79 (switch)
set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
theorem share (p q w:Mark)(col:∀x∈V,exclusive (p x) (q x) (w x)):
    volume (unite p q w)=volume p+volume q+volume w:=by
  have test:∀x y z:Bool,exclusive x y z→(x||y||z).toNat=x.toNat+y.toNat+z.toNat:=by decide +kernel
  unfold volume;rw [←add,←add]
  exact totalCong V _ _ (fun x hx=>test _ _ _ (col x hx))
theorem forced (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(d:Tight79.Precise i j k g r s t H p q w)
    (tie:distance g r+distance g s+distance g t=30)
    (r0:agrees g r i)(s0:agrees g s j)(t0:agrees g t k):
    let m:=unite p q w
    let n:=volume m
    distance g r+n≤15 ∧ distance g s+n≤15 ∧ distance g t+n≤15 ∧
      total (Pivot79.outside i j k) (edits g H)=2*n:=by
  let m:=unite p q w
  have cuts:=Fine79.localRule g H r s t p q w i j k ij ik jk d tie
  have ri:rule g H m p i:=by
    intro x hx
    have z:=(cuts i x hx).2 (by simp)
    simpa [ij,ik] using z
  have rB:=fullCost g r H m p i d.fit1 r0 d.h1
    (fun x _ hx=>by simp [m,unite,hx]) ri
  have rj:rule g H m q j:=by
    intro x hx
    have z:=(cuts j x hx).2 (by simp)
    simpa [Ne.symm ij,jk] using z
  have sB:=fullCost g s H m q j d.fit2 s0 d.h2
    (fun x _ hx=>by simp [m,unite,hx]) rj
  have rk:rule g H m w k:=by
    intro x hx
    have z:=(cuts k x hx).2 (by simp)
    simpa [Ne.symm ik,Ne.symm jk] using z
  have tB:=fullCost g t H m w k d.fit3 t0 d.h3
    (fun x _ hx=>by simp [m,unite,hx]) rk
  have e:=share p q w d.ex
  have A:=(Large79.splitAxes i j k ij ik jk).2.2.2
  have J:=Large79.reordering A (edits g H)
  change edits g H i+(edits g H j+(edits g H k+total (Pivot79.outside i j k) (edits g H)))=sum (D g H) at J
  rw [totalD,d.h0] at J
  unfold m at rB sB tB
  dsimp only
  omega
end Rigidity79
end

-- phase79/Columns79.lean
section
namespace Columns79
open Core75 Bound75 Shared78 PairBase78 Slot79
set_option maxRecDepth 4800
set_option maxHeartbeats 900000
def colCost (g h:Graph)(i:Axis):=BaseTri78.single (diff g h) i
theorem price (g h:Graph)(i:Axis):edits g h i=2*colCost g h i:=by
  unfold edits colCost BaseTri78.single Edge76.lower
  rw [filtered]
  exact double (Charge79.D g h i) i (by intro x;simp [Charge79.D,diff,same])
theorem parity (g h:Graph)(i:Axis):(colCost g h i+col g i)%2=col h i%2:=by
  have t:∀p q:Bool,(p^^q).toNat+p.toNat=q.toNat+2*(p && !q).toNat:=by decide +kernel
  have u:=totalCong (Edge76.lower i) _ _ (fun x _=>t (on g x i) (on h x i))
  rw [add,add,scale]at u
  change colCost g h i+col g i=col h i+2*_ at u
  omega
theorem allParity (H:Graph)(o:allOdd H)(i j:Axis):col H i%2=col H j%2:=by
  by_cases h:i=j
  · simp [h]
  exact commonParity H i j h (fun x hx=>o x hx _ _ h)
theorem tally (l:List Axis)(len:l.length=5)(nd:l.Nodup)(g H:Graph)
    (o:allOdd H)(h:Axis)(mem:h∈l)(A:isA g h)(n:Nat)
    (shapes:n=0 ∨ n=4 ∨ n=5)(ed:total l (edits g H)=2*n):
    (n=4 ∧ col H h%2=0 ∧ ∀a∈l,colCost g H a=if a=h then 0 else 1) ∨
    (n=5 ∧ col H h%2=1):=by
  have n0:total l (colCost g H)=n:=by
    rw [totalCong _ _ _ (fun i _=>price g H i),scale] at ed
    omega
  let base:=fun a:Axis=>if a=h then col H h%2 else 1-col H h%2
  let over:=fun a:Axis=>colCost g H a/2
  have pt(a:Axis):colCost g H a=base a+2*over a:=by
    have v:=parity g H a
    have u:=allParity H o a h
    unfold base over;by_cases e:a=h
    · subst a;rw [A.1]at v;rw [if_pos rfl];omega
    rw [A.2 a e] at v;rw [if_neg e];omega
  have total0:total l base=(if col H h%2=0 then 4 else 1):=by
    have u:total l (fun a=>if a=h then 1 else 0)=1:=by rw [pick _ nd,if_pos mem]
    by_cases even0:col H h%2=0
    · have z(a:Axis):base a+(if a=h then 1 else 0)=1:=by unfold base;split <;>omega
      have eq:=totalCong l _ _ (fun a _=>z a)
      rw [add,const,len,u] at eq
      rw [if_pos even0];omega
    have z(a:Axis):base a=(if a=h then 1 else 0):=by unfold base;split <;>omega
    rw [if_neg even0,totalCong l _ _ (fun a _=>z a),u]
  have v:=totalCong l _ _ (fun a _=>pt a)
  rw [add,scale,n0] at v
  by_cases hz:col H h%2=0
  · rw [if_pos hz]at total0
    have nn:n=4:=by omega
    left;refine ⟨nn,hz,?_⟩
    have e:=Fine79.saturated l base (colCost g H) (fun a _=>by have b:=pt a;omega) (by omega)
    intro a ha;rw [←e a ha];simp [base,hz]
  rw [if_neg hz]at total0
  right;omega
end Columns79
end

-- phase79/Square79.lean
section
namespace Square79
open Core75 Bound75 Inside79 Shared78 Charge79
set_option maxHeartbeats 900000
set_option maxRecDepth 4600
def arm (m:Mark)(a:Axis):=total V (twiceIn m a)
def side (m:Mark)(a:Axis)(v:Bool):Mark:=fun x=>m x && (x.testBit a.val == v)
theorem halves (m:Mark)(a:Axis):volume (side m a true)+volume (side m a false)=volume m:=by
  unfold volume;rw [←add]
  apply totalCong;intro x _
  unfold side;cases m x <;>cases x.testBit a.val <;>decide
theorem cross (m:Mark)(a:Axis)(v:Bool):arm m a≤2*volume (side m a v):=by
  rw [←both _ a]
  apply totalLe; intro x _
  unfold twiceIn N side;rw [Edge76.bit]
  cases m x <;>cases m (step x a) <;>cases x.testBit a.val <;>cases v <;>decide
theorem addUp (m:Mark)(a:Axis):
    sum (twiceIn m)=sum (twiceIn (side m a true))+sum (twiceIn (side m a false))+arm m a:=by
  have q(d:Axis)(x:Nat):twiceIn m d x=twiceIn (side m a true) d x+twiceIn (side m a false) d x+
      (if d=a then twiceIn m d x else 0):=by
    unfold twiceIn side
    by_cases e:d=a
    · subst d;rw [if_pos rfl,Edge76.bit];cases m x <;>cases m (step x a) <;>cases x.testBit a.val <;>decide
    rw [if_neg e,Edge76.stay x d a e];cases m x <;>cases m (step x d) <;>cases x.testBit a.val <;>decide
  have e(d:Axis):arm m d=arm (side m a true) d+arm (side m a false) d+(if d=a then arm m d else 0):=by
    have k:=totalCong V _ _ (fun x _=>q d x)
    rw [add,add]at k;by_cases f:d=a <;>simpa [arm,f,const] using k
  have t:=totalCong axes _ _ (fun d _=>e d)
  rw [add,add,pick _ Sites75.nodup,if_pos (Sites75.member a)]at t
  exact t
theorem square (m:Mark)(four:volume m=4)(all:sum (twiceIn m)=8)(a:Axis)(pos:arm m a≠0):
    arm m a=4 ∧ ∀x∈V,m (step x a)=m x:=by
  have eq:=halves m a
  have b:=cross m a true
  have c:=cross m a false
  have t:=addUp m a
  have l:=totalI (side m a true) (by omega)
  have r:=totalI (side m a false) (by omega)
  have test:∀u v:Fin 5,u.val+v.val=4→0<u.val→0<v.val→Gauge78.E u.val+Gauge78.E v.val≤2:=by decide +kernel
  have z:Gauge78.E (volume (side m a true))+Gauge78.E (volume (side m a false))≤2:=
    by
      have a1:volume (side m a true)<5:=by omega
      have a2:volume (side m a false)<5:=by omega
      have t1:volume (side m a true)>0:=by omega
      have t2:volume (side m a false)>0:=by omega
      exact test ⟨_,a1⟩ ⟨_,a2⟩ (eq.trans four) t1 t2
  have vz:arm m a=4:=by omega
  have pt(x:Nat):2*twiceIn m a x≤N m a x:=by
    unfold twiceIn N;cases m x <;>cases m (step x a) <;>decide
  have q:total V (N m a)≤total V (fun x=>2*twiceIn m a x):=by
    rw [both,scale];change 2*volume m≤2*arm m a;omega
  have sat:=Fine79.saturated V _ _ (fun x _=>pt x) q
  refine ⟨vz,?_⟩
  intro x hx
  have pp:=sat x hx
  unfold twiceIn N at pp
  cases h:m x <;>cases h':m (step x a) <;>simp [h,h'] at *
end Square79
end

-- phase79/Shade79.lean
section
namespace Shade79
open Core75 Bound75 Shared78 Charge79 Inside79 Square79
set_option maxRecDepth 5000
set_option maxHeartbeats 700000
theorem still (u:Mark)(even0:volume u%2=0)(a:Axis)(short:total V (fun x=>(slope u x a).toNat)≤2):
    ∀x∈V,slope u x a=false:=by
  have v(x:Nat):(slope u x a).toNat+2*twiceIn u a x=N u a x:=by
    unfold slope twiceIn N;cases u x <;>cases u (step x a) <;>decide
  have z:=totalCong V _ _ (fun x _=>v x)
  rw [add,scale,both] at z
  have e:=PairBase78.double (twiceIn u a) a (by intro x;simp [twiceIn,twice,Bool.and_comm])
  intro x hx
  have b:=Sites75.one V List.nodup_range x hx (fun x=>(slope u x a).toNat)
  have no:(slope u x a).toNat=0:=by omega
  cases h:slope u x a <;>simp [h] at *
theorem armLight (m:Mark)(h:Axis)(four:volume m=4)(all:sum (twiceIn m)=8):
    ∃a,a≠h ∧ arm m a≠0:=by
  apply Classical.byContradiction;intro fail
  have test(a:Axis):arm m a≤if a=h then 4 else 0:=by
    by_cases z:arm m a=0
    · simp [z]
    have e:¬a≠h:=fun u=>fail ⟨a,u,z⟩
    have y: a=h:=Classical.byContradiction e
    rw [if_pos y,(square m four all a z).1];decide
  have v:=totalLe axes _ _ (fun a _=>test a)
  rw [pick _ Sites75.nodup,if_pos (Sites75.member h)]at v
  change sum (twiceIn m)≤4 at v
  omega
theorem none (m:Mark)(a:Axis)(never:∀x∈V,N m a x≤1):arm m a=0:=by
  have t(x:Nat)(hx:x∈V):twiceIn m a x=0:=by
    have b:=never x hx
    unfold N at b;unfold twiceIn
    cases h:m x <;>cases u:m (step x a) <;>simp [h,u] at *
  unfold arm;rw [totalCong _ _ _ t,const,Nat.mul_zero]
theorem oddColor (g H:Graph)(a:Axis)(p q w:Mark)
    (cost:Slot79.edits g H a=2)
    (same:∀x∈V,unite p q w (step x a)=unite p q w x)
    (rule:∀x∈V, (N (unite p q w) a x=0 → diff g H x a=false) ∧
       (N (unite p q w) a x=2 → diff g H x a=(slope p x a||slope q x a||slope w x a))):
    volume p%2=1 ∨ volume q%2=1 ∨ volume w%2=1:=by
  have key(x:Nat)(hx:x∈V):diff g H x a=(slope p x a||slope q x a||slope w x a):=by
    cases e:unite p q w x
    · have f:unite p q w (step x a)=false:=(same x hx).trans e
      rw [(rule x hx).1 (by simp [N,e,f])]
      simp [unite] at e f
      simp [slope,e,f]
    exact (rule x hx).2 (by simp [N,same x hx,e])
  apply Classical.byContradiction;intro n
  have no(u:Mark)(even0:volume u%2=0)(le:∀x∈V,(slope u x a).toNat≤D g H a x):
      ∀x∈V,slope u x a=false:=by
    have z:=totalLe V _ _ le
    change _ ≤ Slot79.edits g H a at z
    exact still u even0 a (by omega)
  have test:∀a b c:Bool,a.toNat≤(a||b||c).toNat ∧ b.toNat≤(a||b||c).toNat ∧
      c.toNat≤(a||b||c).toNat:=by decide +kernel
  have u:=no p (by omega) (by intro x hx;rw [D,key x hx];exact (test _ _ _).1)
  have v:=no q (by omega) (by intro x hx;rw [D,key x hx];exact (test _ _ _).2.1)
  have z:=no w (by omega) (by intro x hx;rw [D,key x hx];exact (test _ _ _).2.2)
  have b(x:Nat)(hx:x∈V):D g H a x=0:=by simp [D,key x hx,u x hx,v x hx,z x hx]
  unfold Slot79.edits at cost
  rw [totalCong V _ _ b,const]at cost
  omega
end Shade79
end

-- phase79/Light79.lean
section
namespace Light79
open Core75 Fold75 Bound75 Repair75 Shared78 Inside79 Charge79 Slot79 Columns79
open PairBase78 (col isA)
set_option maxRecDepth 5300
set_option maxHeartbeats 1200000
theorem hues (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(d:Tight79.Precise i j k g r s t H p q w)
    (tie:distance g r+distance g s+distance g t=30)
    (r0:agrees g r i)(s0:agrees g s j)(t0:agrees g t k)
    (h:Axis)(A:isA g h)(u:i≠h)(v:j≠h)(z:k≠h):
    (distance g r+volume p)%2=col H h%2 ∧
    (distance g s+volume q)%2=col H h%2 ∧
    (distance g t+volume w)%2=col H h%2:=by
  let m:=unite p q w
  have cuts:=Fine79.localRule g H r s t p q w i j k ij ik jk d tie
  have ri:rule g H m p i:=by
    intro x hx
    have z:=(cuts i x hx).2 (by simp)
    simpa [ij,ik] using z
  have rB:=fullCost g r H m p i d.fit1 r0 d.h1
    (fun x _ hx=>by simp [m,unite,hx]) ri
  have rj:rule g H m q j:=by
    intro x hx
    have z:=(cuts j x hx).2 (by simp)
    simpa [Ne.symm ij,jk] using z
  have sB:=fullCost g s H m q j d.fit2 s0 d.h2
    (fun x _ hx=>by simp [m,unite,hx]) rj
  have rk:rule g H m w k:=by
    intro x hx
    have z:=(cuts k x hx).2 (by simp)
    simpa [Ne.symm ik,Ne.symm jk] using z
  have tB:=fullCost g t H m w k d.fit3 t0 d.h3
    (fun x _ hx=>by simp [m,unite,hx]) rk
  have p0:=parity g H i
  have q0:=price g H i
  rw [A.2 _ u,allParity H d.odd i h] at p0
  have p1:=parity g H j
  have q1:=price g H j
  rw [A.2 _ v,allParity H d.odd j h] at p1
  have p2:=parity g H k
  have q2:=price g H k
  rw [A.2 _ z,allParity H d.odd k h] at p2
  omega
def shape4 (x y z:Nat):=x+y+z=30 ∧ x≤11 ∧ y≤11 ∧ z≤11 ∧ (x≠10 ∨ y≠10 ∨ z≠10)
theorem profile (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (r0:agrees g r i)(s0:agrees g s j)(t0:agrees g t k)
    (low:∀h,allOdd h→15≤distance g h)
    (tie:distance g r+distance g s+distance g t=30)
    (h:Axis)(A:isA g h)(u:i≠h)(v:j≠h)(z:k≠h):
    ∃H p q w,Tight79.Precise i j k g r s t H p q w ∧
     ((volume (unite p q w)=4 ∧ shape4 (distance g r) (distance g s) (distance g t)) ∨
      (volume (unite p q w)=5 ∧ distance g r=10 ∧ distance g s=10 ∧ distance g t=10 ∧
         volume p%2=1 ∧ volume q%2=1 ∧ volume w%2=1)):=by
  obtain ⟨H,p,q,w,d⟩:=Tight79.equality _ _ _ ij ik jk _ _ _ _ ro so to' low tie
  refine ⟨H,p,q,w,d,?_⟩
  let l:=Pivot79.outside i j k
  let m:=unite p q w
  have same:(k::l).Perm (common i j):=(Large79.splitAxes _ _ _ ij ik jk).1
  have len:l.length=5:=by
    have e:=same.length_eq
    rw [List.length_cons,Common78.size _ _ ij] at e;omega
  have nd:l.Nodup:=Sites75.nodup.filter _
  have member(a:Axis)(ok:a≠i∧a≠j∧a≠k):a∈l:=by simp [l,Pivot79.outside,Sites75.member,ok]
  have hb:=Rigidity79.forced _ _ _ _ _ _ _ _ _ _ _ ij ik jk d tie r0 s0 t0
  have hs:=hues _ _ _ _ _ _ _ _ _ _ _ ij ik jk d tie r0 s0 t0 h A u v z
  rcases tally l len nd g H d.odd h (member _ ⟨Ne.symm u,Ne.symm v,Ne.symm z⟩) A _ d.shapes hb.2.2.2
    with ⟨four,even0,slots⟩|⟨five,odd⟩
  · have ev:sum (twiceIn m)=8:=by unfold m;rw [d.internal,four]
    obtain ⟨a,light,pos⟩:=Shade79.armLight m h four ev
    have inv:∀x∈V,m (step x a)=m x:=(Square79.square m four ev a pos).2
    have rules:=Fine79.localRule _ _ _ _ _ _ _ _ _ _ _ ij ik jk d tie a
    have cool:a≠i∧a≠j∧a≠k:=by
      have no:a=i ∨ a=j ∨ a=k→False:=fun e=>pos (Shade79.none _ _ (fun x hx=>((rules x hx).2 e).1))
      exact ⟨fun e=>no (.inl e),fun e=>no (.inr (.inl e)),fun e=>no (.inr (.inr e))⟩
    have fee:edits g H a=2:=by rw [price,slots a (member a cool),if_neg light]
    have flag:=Shade79.oddColor g H a p q w fee inv (fun x hx=>(rules x hx).1 cool)
    left;unfold shape4;dsimp only at hb;omega
  right;dsimp only at hb;omega
end Light79
end

-- phase79/Empty79.lean
section
namespace Empty79
open Core75 Fold75 Bound75 Repair75 Shared78 Inside79 Charge79 Slot79 Columns79
open PairBase78 (col isA)
set_option maxRecDepth 5700
set_option maxHeartbeats 1250000
def repairs (g:Graph)(R:Axis→Graph):=∀a,agrees g (R a) a ∧ oddShores (R a) a
def d (g:Graph)(R:Axis→Graph)(a:Axis):=distance g (R a)
def low (g:Graph):=∀h,allOdd h→15≤distance g h
def ties (g:Graph)(R:Axis→Graph)(i j k:Axis):=d g R i+d g R j+d g R k=30
def excluded (g:Graph)(R:Axis→Graph):=∀i j k:Axis,i≠j→i≠k→j≠k→ties g R i j k→
  ∀H p q w,Tight79.Precise i j k g (R i) (R j) (R k) H p q w→
  volume (unite p q w)≠4 ∧ volume (unite p q w)≠5
theorem nullMark (p:Mark)(z:volume p=0)(x:Nat)(hx:x∈V):p x=false:=by
  have e:=Sites75.one V List.nodup_range x hx (fun y=>(p y).toNat)
  change (p x).toNat≤volume p at e
  rw [z] at e
  cases h:p x <;>simp [h] at *
theorem matched (g H r:Graph)(p:Mark)(a:Axis)(z:volume p=0)
    (fit:Pivot79.fit H r a p)(keep:agrees g r a)(len:distance g (Pivot79.switch H p)=15):
    (∀b,b≠a→colCost g H b=colCost g r b) ∧ distance g r+colCost g H a=15:=by
  have u(x:Nat)(hx:x∈V)(b:Axis):slope p x b=false:=by
    simp [slope,nullMark p z x hx,nullMark p z _ (small x b hx)]
  constructor
  · intro b hb;apply totalCong;intro x hx
    have v:x∈V:=(List.mem_filter.mp hx).1
    simp [diff,fit x v b hb,u x v]
  have y:=horizontal g r H p a fit keep
  have eq:edits g (Pivot79.switch H p) a=edits g H a:=by
    apply totalCong;intro x hx;simp [D,diff,Pivot79.onSwitch,u x hx]
  rw [eq,price,len] at y
  omega
structure Result (g:Graph)(R:Axis→Graph)(i j k:Axis)(H:Graph):Prop where
  odd:allOdd H
  dist:distance g H=15
  ci:d g R i+colCost g H i=15
  cj:d g R j+colCost g H j=15
  ck:d g R k+colCost g H k=15
  shared:∀a,a≠i→colCost g H a=colCost g (R i) a
  out:∀a,a≠i→a≠j→a≠k→colCost g H a=0
theorem support (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k):
    ∃H,Result g R i j k H:=by
  obtain ⟨H,a,b,c,v⟩:=Tight79.equality _ _ _ ij ik jk _ _ _ _ (q i).2 (q j).2 (q k).2 prior tie
  have f:=ext i j k ij ik jk tie H a b c v
  have e:=v.shapes
  dsimp only at e
  have z:volume (unite a b c)=0:=by omega
  have w:=Rigidity79.share _ _ _ v.ex
  have x:=matched _ _ _ _ _ (show volume a=0 by omega) v.fit1 (q i).1 v.h1
  have y:=matched _ _ _ _ _ (show volume b=0 by omega) v.fit2 (q j).1 v.h2
  have t:=matched _ _ _ _ _ (show volume c=0 by omega) v.fit3 (q k).1 v.h3
  refine ⟨H,v.odd,v.h0,x.2,y.2,t.2,x.1,?_⟩
  intro u h1 h2 h3
  let l:=Pivot79.outside i j k
  have m:u∈l:=by simp [l,Pivot79.outside,h1,h2,h3,Sites75.member]
  have u0:=Sites75.one l (Sites75.nodup.filter _) u m (edits g H)
  have rr:total l (edits g H)=2*volume (unite a b c):=
    (Rigidity79.forced _ _ _ _ _ _ _ _ _ _ _ ij ik jk v tie (q i).1 (q j).1 (q k).1).2.2.2
  rw [rr,z,price]at u0
  omega
theorem overlap (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (i j k l:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(il:i≠l)(jl:j≠l)(kl:k≠l)
    (a:ties g R i j k)(b:ties g R i j l):d g R k=15 ∧ d g R l=15:=by
  obtain ⟨H,h⟩:=support g R q prior ext _ _ _ ij ik jk a
  obtain ⟨J,j0⟩:=support g R q prior ext _ _ _ ij il jl b
  have H0:=h.ck
  have a1:=h.shared k (Ne.symm ik)
  have b1:=j0.shared k (Ne.symm ik)
  have c1:=j0.out k (Ne.symm ik) (Ne.symm jk) kl
  unfold ties at *;omega
end Empty79
end

-- phase79/Sum79.lean
section
namespace Sum79
open Core75 Bound75 Shared78 Empty79 Columns79
open PairBase78 (col)
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
def oneEven (g:Graph)(h:Axis):=col g h%2=0 ∧ ∀a,a≠h→col g a%2=1
theorem outside4 (i j k h:Axis):∃a:Axis,a≠i∧a≠j∧a≠k∧a≠h:=by
  apply Classical.byContradiction
  intro fail
  let u:=fun i a:Axis=>if a=i then 1 else 0
  have e(a:Axis):1≤u i a+u j a+u k a+u h a:=by
    by_cases x:a=i
    · unfold u;rw [if_pos x];omega
    by_cases y:a=j
    · unfold u;rw [if_pos y];omega
    by_cases z:a=k
    · unfold u;rw [if_pos z];omega
    by_cases w:a=h
    · unfold u;rw [if_pos w];omega
    exact (fail ⟨a,x,y,z,w⟩).elim
  have v(a:Axis):total axes (u a)=1:=by unfold u;rw [pick _ Sites75.nodup,if_pos (Sites75.member a)]
  have b:=totalLe axes _ _ (fun a _=>e a)
  rw [const,add,add,add,v,v,v,v]at b
  change 8≤4 at b
  omega
theorem mix (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(prof:oneEven g h)(i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k):
    (i=h ∨ j=h ∨ k=h) ∧ (11≤d g R i ∨ 11≤d g R j ∨ 11≤d g R k):=by
  obtain ⟨H,m⟩:=support _ _ q prior ext _ _ _ ij ik jk tie
  obtain ⟨a,ai,aj,ak,ah⟩:=outside4 i j k h
  have z:=parity g H a
  rw [m.out _ ai aj ak,Nat.zero_add,prof.2 _ ah]at z
  have key(b:Axis):col H b%2=1:=(allParity H m.odd b a).trans z.symm
  constructor
  · by_cases f:i=h
    · exact .inl f
    by_cases s:j=h
    · exact .inr (.inl s)
    by_cases t:k=h
    · exact .inr (.inr t)
    have b:=parity g H h
    rw [m.out h (Ne.symm f) (Ne.symm s) (Ne.symm t),Nat.zero_add,prof.1,key]at b
    omega
  have v(b:Axis)(ne:b≠h):colCost g H b%2=0:=by
    have e:=parity g H b
    have o:=prof.2 _ ne
    rw [key]at e;omega
  unfold ties at tie
  have e:=m.ci;have f:=m.cj
  by_cases y:i=h
  · have u:=v j (by rw [←y];exact Ne.symm ij)
    omega
  have u:=v i y
  omega
theorem collect (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(w:Axis→Nat)(n:Nat)
    (rest:∀a,a≠i→a≠j→a≠k→n≤w a):
    w i+w j+w k+5*n≤total axes w:=by
  let l:=Pivot79.outside i j k
  have p:(i::j::k::l).Perm axes:=(Large79.splitAxes _ _ _ ij ik jk).2.2.2
  have e:=p.length_eq
  change l.length+1+1+1=8 at e
  have u:=totalLe l (fun _=>n) w (by
    intro a m
    have b:a≠i∧a≠j∧a≠k:=by simpa [l,Pivot79.outside,Sites75.member] using m
    exact rest a b.1 b.2.1 b.2.2)
  rw [const,show l.length=5 by omega]at u
  rw [←Large79.reordering p w]
  change _ ≤ w i+(w j+(w k+total l w));omega
theorem thirty (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k):30≤d g R i+d g R j+d g R k:=
  Threshold79.thirty i j k ij ik jk _ _ _ _ (q i).2 (q j).2 (q k).2 prior
theorem anyTie (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k)(n:Nat)(n0:n≤14)
    (big:n≤d g R i ∨ n≤d g R j ∨ n≤d g R k):
    30+5*(n+1)≤total axes (d g R):=by
  have aux(i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k)(cap:n≤d g R k):
      30+5*(n+1)≤total axes (d g R):=by
    have b:=collect i j k ij ik jk (d g R) (n+1) (by
      intro a ai aj ak
      have t:=thirty g R q prior _ _ _ ij (Ne.symm ai) (Ne.symm aj)
      by_cases y:ties g R i j a
      · have v:=overlap _ _ q prior ext _ _ _ _ ij ik jk (Ne.symm ai) (Ne.symm aj) (Ne.symm ak) tie y
        omega
      unfold ties at y tie
      omega)
    unfold ties at tie;omega
  rcases big with m|m|m
  · exact aux j k i jk (Ne.symm ij) (Ne.symm ik) (by unfold ties at *;omega) m
  · exact aux i k j ik ij (Ne.symm jk) (by unfold ties at *;omega) m
  exact aux i j k ij ik jk tie m
theorem ninety (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(prof:oneEven g h)(i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(tie:ties g R i j k):
    90≤total axes (d g R):=
  anyTie _ _ q prior ext _ _ _ ij ik jk tie 11 (by decide) (mix _ _ q prior ext _ prof _ _ _ ij ik jk tie).2
end Sum79
end

-- phase79/Totals79.lean
section
namespace Totals79
open Core75 Bound75 Shared78 Empty79 Sum79
set_option maxHeartbeats 800000
theorem groups (w:Axis→Nat)(p:Nat)(lo:∀i j k:Axis,i≠j→i≠k→j≠k→p≤w i+w j+w k):
    p+5*((p+2)/3)≤total axes w:=by
  let n:=(p+2)/3
  have pickTwo:∃i j:Axis,i≠j∧∀a,a≠i→a≠j→n≤w a:=by
    by_cases a:∃i:Axis,w i<n
    · obtain ⟨i,hi⟩:=a
      by_cases b:∃j:Axis,i≠j∧w j<n
      · obtain ⟨j,hj,z⟩:=b
        exact ⟨i,j,hj,fun a h0 h1=>by
          have x:=lo i j a hj (Ne.symm h0) (Ne.symm h1)
          unfold n at *;omega⟩
      obtain ⟨j,hj,_⟩:=outside4 i i i i
      exact ⟨i,j,Ne.symm hj,fun a h0 _=>Nat.le_of_not_gt (fun v=>b ⟨a,Ne.symm h0,v⟩)⟩
    exact ⟨0,1,by decide,fun x _ _=>Nat.le_of_not_gt (fun v=>a ⟨x,v⟩)⟩
  obtain ⟨i,j,ij,okay⟩:=pickTwo
  obtain ⟨k,ki,kj,_⟩:=outside4 i j i j
  have v:=lo _ _ _ ij (Ne.symm ki) (Ne.symm kj)
  have t:=collect _ _ _ ij (Ne.symm ki) (Ne.symm kj) w n (fun a h0 h1 _=>okay a h0 h1)
  unfold n at t;omega
def someTie (g:Graph)(R:Axis→Graph):=∃i j k:Axis,i≠j∧i≠k∧j≠k∧ties g R i j k
theorem without (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(no:¬someTie g R):
    86≤total axes (d g R):=by
  refine groups (d g R) 31 ?_
  intro i j k ij ik jk
  have v:=Sum79.thirty _ _ q prior _ _ _ ij ik jk
  have t:¬ties g R i j k:=fun h=>no ⟨i,j,k,ij,ik,jk,h⟩
  unfold ties at t;omega
theorem generic (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R):
    85≤total axes (d g R):=by
  by_cases h:someTie g R
  · obtain ⟨i,j,k,ij,ik,jk,t⟩:=h
    exact anyTie _ _ q prior ext _ _ _ ij ik jk t 10 (by decide) (by unfold ties at t;omega)
  have b:=without _ _ q prior h;omega
theorem evenOne (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(profile:oneEven g h):86≤total axes (d g R) ∧ (someTie g R→90≤total axes (d g R)):=by
  have z(v:someTie g R):90≤total axes (d g R):=by
    obtain ⟨i,j,k,ij,ik,jk,t⟩:=v
    exact ninety _ _ q prior ext _ profile _ _ _ ij ik jk t
  refine ⟨?_,z⟩
  by_cases a:someTie g R
  · have b:=z a;omega
  exact without _ _ q prior a
theorem light (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(profile:oneEven g h)(i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (u:i≠h)(v:j≠h)(w:k≠h):31≤d g R i+d g R j+d g R k:=by
  have p:=Sum79.thirty _ _ q prior _ _ _ ij ik jk
  by_cases b:ties g R i j k
  · rcases (mix _ _ q prior ext _ profile _ _ _ ij ik jk b).1 with c|c|c
    · exact (u c).elim
    · exact (v c).elim
    · exact (w c).elim
  unfold ties at b;omega
theorem profileA (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(ext:excluded g R)
    (h:Axis)(prof:PairBase78.isA g h):86≤total axes (d g R) ∧ (someTie g R→90≤total axes (d g R)):=by
  apply evenOne g R q prior ext h
  exact ⟨by simp [prof.1],fun a ha=>by simp [prof.2 a ha]⟩
end Totals79
end

-- phase80/Project80.lean
section
namespace Project80
open Core75 Fold75 Degree75 Bound75 Shared78 Columns79 Inside79
open BaseTri78 (single)
set_option maxHeartbeats 650000
set_option maxRecDepth 4300
abbrev plane (i:Axis):=common i i
theorem seven (i:Axis):(plane i).length=7:=by
  have h:∀j:Axis,(plane j).length=7:=by decide +kernel
  exact h i
theorem separate (f:Axis→Nat)(i:Axis):total (plane i) f+f i=total axes f:=by
  have z:total axes (fun a=>if a=i then f a else 0)=f i:=by
    rw [pick _ Sites75.nodup,if_pos (Sites75.member i)]
  unfold plane common;rw [filtered,←z,←add]
  apply totalCong;intro a _;by_cases h:a=i <;>simp [h]
theorem parts (g H:Graph)(i:Axis):part (plane i) (diff g H)+colCost g H i=distance g H:=by
  rw [←distEq];exact separate (single (diff g H)) i
def inside (f:Mark):Lab:=fun x a=>f x && f (step x a)
def both (u v:Lab):Lab:=fun x a=>u x a && v x a
theorem arm (f:Mark)(a:Axis):Square79.arm f a=2*single (inside f) a:=by
  unfold single Edge76.lower;rw [filtered]
  exact PairBase78.double (twiceIn f a) a (by intro x;simp [twiceIn,twice,Bool.and_comm])
theorem measure (f:Mark)(l:List Axis):
    part l (slope f)+2*part l (inside f)=l.length*volume f:=by
  have t(a:Axis):single (slope f) a+2*single (inside f) a=volume f:=by
    have e(x:Nat):(slope f x a).toNat+2*twiceIn f a x=Charge79.N f a x:=by
      unfold Charge79.N slope twiceIn;cases f x <;>cases f (step x a) <;>decide
    have c:=totalCong V _ _ (fun x _=>e x)
    rw [add,scale,Charge79.both] at c
    have v:=Boundary78.double [a] f
    have k:=arm f a
    simp only [Boundary78.rate,part,total,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,Nat.add_zero] at v
    change total V (fun x=>(slope f x a).toNat)=2*single (slope f) a at v
    change _ + 2*Square79.arm f a=_ at c
    omega
  have e:=totalCong l _ _ (fun a _=>t a)
  rw [add,scale,const] at e
  exact e
theorem inner (i:Axis)(f:Mark)(z:volume f≤32):part (plane i) (inside f)≤Gauge78.E (volume f):=by
  have b:=leAll i i (inside f)
  have c:=Charge79.totalI f z
  have u:=totalCong axes _ _ (fun a _=>arm f a)
  rw [scale] at u
  change Charge79.sum (twiceIn f)=2*part axes (inside f) at u
  unfold plane;omega
theorem charge (l:List Axis)(g H r:Graph)(f:Mark)
    (eq:∀x∈V,∀a∈l,diff H r x a=slope f x a):
    part l (diff g r)+2*part l (both (diff g H) (slope f))=
    part l (diff g H)+part l (slope f):=by
  have test:∀a b c:Bool,(a^^c).toNat+2*((a^^b)&&(b^^c)).toNat=
      (a^^b).toNat+(b^^c).toNat:=by decide +kernel
  unfold part;rw [←scale,←add,←add]
  apply totalCong;intro a ha;rw [←scale,←add,←add]
  apply totalCong;intro x hx
  simp only [both,←eq _ (List.mem_filter.mp hx).1 a ha,diff]
  exact test _ _ _
theorem toward (i:Axis)(g H r:Graph)(f:Mark)(eq:potential i i (diff H r) f):
    distance g (Pivot79.switch H f)≤distance g r+colCost g H i+volume f:=by
  let B:=Pivot79.switch H f
  have t:=parts g B i
  have j:=parts g r i
  have v:part (plane i) (diff g B)=part (plane i) (diff g r):=by
    apply eqC;intro x hx a ha
    simp only [diff,B,Pivot79.onSwitch,←eq x hx a ha]
    cases on g x a <;>cases on H x a <;>cases on r x a <;>rfl
  have q:colCost g B i≤colCost g H i+single (slope f) i:=by
    unfold colCost single;rw [←add]
    apply totalLe;intro x _
    simp only [diff,B,Pivot79.onSwitch]
    cases on g x i <;>cases on H x i <;>cases slope f x i <;>decide
  have z:single (slope f) i≤volume f:=slopeLe _ _
  change distance g B≤_
  omega
end Project80
end

-- phase80/Savings80.lean
section
namespace Savings80
open Core75 Fold75 Bound75 Repair75 Shared78 Columns79 Inside79 Project80
open BaseTri78 (single)
set_option maxHeartbeats 800000
set_option maxRecDepth 5000
def hits (g H:Graph)(i:Axis)(f:Mark):=part (plane i) (both (diff g H) (slope f))
def links (i:Axis)(f:Mark):=part (plane i) (inside f)
theorem perColumn (g H:Graph)(a:Axis)(f:Mark):
    single (both (diff g H) (slope f)) a≤min (colCost g H a) (volume f):=by
  have test:∀a b:Bool,(a&&b).toNat≤a.toNat ∧ (a&&b).toNat≤b.toNat:=by decide +kernel
  have x:=totalLe (Edge76.lower a) _ _ (fun y _=>(test (diff g H y a) (slope f y a)).1)
  have z:=totalLe (Edge76.lower a) _ _ (fun y _=>(test (diff g H y a) (slope f y a)).2)
  have b:=slopeLe f a
  unfold single colCost both BaseTri78.single
  omega
structure Price (g H r:Graph)(i:Axis)(f:Mark):Prop where
  cut:potential i i (diff H r) f
  small:volume f≤6
  tariff:14*volume f≤3*(distance g H-colCost g H i+distance g r)
  cap:links i f≤Gauge78.E (volume f)
  saved:distance g H≤distance g r+colCost g H i+volume f
  rate:distance g r+2*hits g H i f+2*links i f+colCost g H i=distance g H+7*volume f
  slots:hits g H i f≤total (plane i) (fun a=>min (colCost g H a) (volume f))
  harm:hits g H i f+colCost g H i≤distance g H
theorem price (g H r:Graph)(i:Axis)(ho:allOdd H)
    (closest:∀h,allOdd h→distance g H≤distance g h)
    (ok:oddShores r i)(keep:agrees g r i)
    (cap:distance g H-colCost g H i+distance g r≤29):
    ∃f,Price g H r i f:=by
  let l:=plane i
  have oh:oddShores H i:=fun x hx a b ne _ _=>ho x (List.mem_range.mpr hx) a b ne
  obtain ⟨w,hw⟩:=discrepancy H r i i oh ok
  have u:part l (diff g H)+colCost g H i=distance g H:=parts g H i
  have v:part l (diff g r)=distance g r:=by
    have e:=parts g r i
    have m:colCost g r i=0:=BaseTri78.kept g r i keep
    rw [m,Nat.add_zero] at e;exact e
  have t:=triangle H r g l
  have a:part l (diff H r)=part l (slope w):=eqC _ _ _ _ hw
  let f:=Boundary80.select l w
  have e:potential i i (diff H r) f:=fun x hx y hy=>
    (hw x hx y hy).trans (Boundary80.stable l w y hy x)
  have n:l.length=7:=seven i
  have size:14*volume f≤3*part l (slope w):=Boundary80.short l (Sites75.nodup.filter _) n w (by omega)
  have q:volume f≤6:=by omega
  have c:=closest _ (Pivot79.oddSwitch H f ho)
  have pr:=toward i g H r f e
  have h:=charge l g H r f e
  have m:=measure f l
  rw [n] at m
  have z:hits g H i f≤total (plane i) (fun a=>min (colCost g H a) (volume f)):=
    totalLe _ _ _ (fun a _=>perColumn g H a f)
  have y:total (plane i) (fun a=>min (colCost g H a) (volume f))≤part l (diff g H):=
    totalLe _ _ _ (fun a _=>Nat.min_le_left (colCost g H a) (volume f))
  refine ⟨f,e,q,by omega,inner _ _ (by omega),by omega,?_,z,by omega⟩
  unfold hits links;unfold l at h m u v
  omega
end Savings80
end

-- phase80/Sites80.lean
section
namespace Sites80
open Core75 Fold75 Bound75 Repair75 Shared78 Columns79 Inside79 Project80 Savings80
set_option maxHeartbeats 850000
set_option maxRecDepth 4200
def confined (g H:Graph)(i j k:Axis):=∀a:Axis,a≠i→a≠j→a≠k→colCost g H a=0
theorem confinedMax (g H:Graph)(i j k:Axis)(ct:confined g H i j k)(n:Nat)(b:Axis):
    total (plane b) (fun a=>min (colCost g H a) n)≤3*n:=by
  let u:=fun d a:Axis=>if a=d then n else 0
  have t(d:Axis):total axes (u d)=n:=by unfold u;rw [pick _ Sites75.nodup,if_pos (Sites75.member d)]
  have e(a:Axis):min (colCost g H a) n≤u i a+u j a+u k a:=by
    by_cases v:a=i
    · unfold u;rw [if_pos v];omega
    by_cases x:a=j
    · unfold u;rw [if_pos x];omega
    by_cases y:a=k
    · unfold u;rw [if_pos y];omega
    rw [ct _ v x y];omega
  let M:=fun a:Axis=>min (colCost g H a) n
  have a:=totalLe axes M _ (fun a _=>e a)
  rw [add,add,t,t,t]at a
  have z:=separate M b
  change total (plane b) M≤3*n
  omega
def short (n e a:Nat):=(n=4∧e=4∧a=12) ∨
  (n=5∧e=4∧a=15) ∨ (n=5∧e=5∧(a=14∨a=15))
def two (n e a:Nat):=(n=4∧e=3∧a=12) ∨ (n=4∧e=4∧a=11) ∨ (n=6∧e=7∧a=15)
def one (n e a:Nat):=(n=3∧e=2∧a=9) ∨ (n=5 ∧ 3≤e ∧ e≤5 ∧ a+e=18)
theorem classify (d n e a:Nat)(h:d≤14)(z:n≤6)(cap:e≤Gauge78.E n)
    (ed:a≤15)(sub:a≤3*n)(rate:d+2*a+2*e=15+7*n):
    (d≤12∧short n e a) ∨ (d=13∧two n e a) ∨ (d=14∧one n e a):=by
  have v:n=0∨n=1∨n=2∨n=3∨n=4∨n=5∨n=6:=by omega
  unfold short one two
  rcases v with t|t|t|t|t|t|t <;>subst n <;>simp [Gauge78.E] at cap <;>omega
def features (g H:Graph)(a:Axis)(P:Nat→Nat→Nat→Prop)(f:Mark):=
  P (volume f) (links a f) (hits g H a f)
theorem physical (g H r:Graph)(i j k b:Axis)(u:b≠i)(v:b≠j)(w:b≠k)
    (ct:confined g H i j k)(o:allOdd H)(eq:distance g H=15)(low:Empty79.low g)
    (ok:oddShores r b)(keep:agrees g r b)(limit:distance g r≤14):
    ∃f,Price g H r b f ∧
    ((distance g r≤12 ∧ features g H b short f) ∨
     (distance g r=13 ∧ features g H b two f) ∨
     (distance g r=14 ∧ features g H b one f)):=by
  have z:=ct b u v w
  obtain ⟨f,x⟩:=Savings80.price g H r b o (by rw [eq];exact low) ok keep (by omega)
  have n:=confinedMax g H i j k ct (volume f) b
  have s:=x.slots;have h:=x.harm;have e:=x.rate
  exact ⟨f,x,classify (distance g r) (volume f) (links b f) (hits g H b f)
    limit x.small x.cap (by omega) (by omega) (by omega)⟩
end Sites80
end

-- phase80/Tied80.lean
section
namespace Tied80
open Core75 Bound75 Shared78 Inside79 Sites80 Empty79
set_option maxRecDepth 5200
set_option maxHeartbeats 800000
def lacks (g H:Graph)(a:Axis)(P:Nat→Nat→Nat→Prop):=∀m:Mark,¬features g H a P m
def overlap (g H:Graph)(l:List Axis):=
  (∃a∈l,∃b∈l,∃c∈l,a≠b∧a≠c∧b≠c∧lacks g H a two∧lacks g H b two∧lacks g H c two) ∨
  (∃a∈l,∃b∈l,a≠b∧lacks g H a two∧lacks g H a one∧lacks g H b two∧lacks g H b one)
def scarce (g:Graph):=∀H i j k, i≠j→i≠k→j≠k→allOdd H→distance g H=15→confined g H i j k→
   (∀a∈Pivot79.outside i j k,lacks g H a short) ∧ overlap g H (Pivot79.outside i j k)
theorem addThree (l:List Axis)(nd:l.Nodup)(A B C:Axis)(a:A∈l)(b:B∈l)(c:C∈l)
    (ab:A≠B)(ac:A≠C)(bc:B≠C)(w:Axis→Nat):
    w A+w B+w C≤total l w:=by
  let f:=fun a x:Axis=>if x=a then w x else 0
  have one(a:Axis)(h:a∈l):total l (f a)=w a:=by unfold f;rw [pick l nd,if_pos h]
  have t(x:Axis):f A x+f B x+f C x≤w x:=by
    unfold f
    by_cases u:x=A
    · simp [u,ab,ac]
    by_cases v:x=B
    · simp [v,Ne.symm ab,bc]
    simp only [if_neg u,if_neg v];split <;>omega
  have z:=totalLe l _ _ (fun x _=>t x)
  rw [add,add,one A a,one B b,one C c]at z;exact z
theorem five (g H:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)(lim:scarce g)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(o:allOdd H)(z:distance g H=15)(ct:confined g H i j k):
    (∀a∈Pivot79.outside i j k,13≤d g R a) ∧ 68≤total (Pivot79.outside i j k) (d g R):=by
  let l:=Pivot79.outside i j k
  have nd:l.Nodup:=Sites75.nodup.filter _
  have perm:(i::j::k::l).Perm axes:=(Large79.splitAxes _ _ _ ij ik jk).2.2.2
  have size:=perm.length_eq
  change l.length+1+1+1=8 at size
  have len:l.length=5:=by omega
  obtain ⟨v,b⟩:=lim H i j k ij ik jk o z ct
  let w:=fun x=>d g R x-13
  have t(x:Axis)(hx:x∈l):13≤d g R x ∧ (lacks g H x two→1≤w x) ∧
      (lacks g H x two→lacks g H x one→2≤w x):=by
    unfold w d
    by_cases k0:distance g (R x)≤14
    · have u:x≠i∧x≠j∧x≠k:=by simpa [l,Pivot79.outside,Sites75.member] using hx
      obtain ⟨f,_,s⟩:=physical g H (R x) i j k x u.1 u.2.1 u.2.2 ct o z prior (q x).2 (q x).1 k0
      rcases s with h|h|h
      · exact (v x hx f h.2).elim
      · exact ⟨by omega,fun w=>(w f h.2).elim,fun w _=>(w f h.2).elim⟩
      exact ⟨by omega,fun _=>by omega,fun _ w=>(w f h.2).elim⟩
    exact ⟨by omega,fun _=>by omega,fun _ _=>by omega⟩
  refine ⟨fun x hx=>(t x hx).1,?_⟩
  have eq:=totalCong l (d g R) (fun x=>13+w x) (by intro x hx;have u:=(t x hx).1;dsimp only [w];omega)
  rw [add,const,len] at eq
  change 68≤total l (d g R)
  rcases b with ⟨a,ha,b,hb,c,hc,ab,ac,bc,m,n,r⟩|⟨a,ha,b,hb,ab,u,v,y,z⟩
  · have a0:=(t a ha).2.1 m
    have b0:=(t b hb).2.1 n
    have c0:=(t c hc).2.1 r
    have cap:=addThree l nd _ _ _ ha hb hc ab ac bc w
    omega
  have a0:=(t a ha).2.2 u v
  have b0:=(t b hb).2.2 y z
  have cap:=Sites75.pair l nd _ _ ha hb ab w
  omega
theorem tied (g:Graph)(R:Axis→Graph)(q:repairs g R)(prior:low g)
    (ext:excluded g R)(lim:scarce g)(v:Totals79.someTie g R):
    98≤total axes (d g R):=by
  obtain ⟨i,j,k,ij,ik,jk,tie⟩:=v
  obtain ⟨H,a⟩:=support g R q prior ext _ _ _ ij ik jk tie
  have m:=(five g H R q prior lim _ _ _ ij ik jk a.odd a.dist a.out).2
  have p:=(Large79.splitAxes _ _ _ ij ik jk).2.2.2
  rw [←Large79.reordering p (d g R)]
  change _≤d g R i+(d g R j+(d g R k+total (Pivot79.outside i j k) (d g R)))
  unfold ties at tie;omega
end Tied80
end

-- phase80/Local80.lean
section
namespace Local80
open Core75 Fold75 Degree75 Shared78 Inside79 Charge79
open Pivot79 (switch)
open Budget79 (matched cost limit)
set_option maxRecDepth 5500
set_option maxHeartbeats 1250000
def cross (m:Mark)(i j k a:Axis)(x:Nat):=if a=i ∨ a=j ∨ a=k then 0 else twiceIn m a x
theorem localBound : ∀x y z u v w a b c d:Bool,
    exclusive x y z → exclusive u v w → exclusive a b c →
    let l:=x || y || z
    let r:=u || v || w
    let n:=l.toNat+r.toNat
    let e:=(l && r).toNat
    let k:=if a || b || c then n else 0
    let c0:=if a || b || c then 0 else e
    let X:=move d x u
    let Y:=move d y v
    let Z:=move d z w
    let h:=(if a then 0 else X)+(if b then 0 else Y)+(if c then 0 else Z)
    d.toNat+X+Y+Z+n ≤ 2*h+2*c0+2*k ∧
    2*d.toNat+2*n ≤ 2*h+2*e+2*c0+2*k:=by decide +kernel
theorem tally (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(col:∀x∈V,exclusive (p x) (q x) (w x))
    (r0:matched r H p i)(s0:matched s H q j)(t0:matched t H w k)
    (a:Axis)(x:Nat)(hx:x∈V):
    let m:=unite p q w
    let T:=D g r a x+D g s a x+D g t a x
    D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      ≤ 2*T+2*cross m i j k a x+2*K m i j k a x ∧
    2*D g H a x+2*N m a x≤2*T+2*twiceIn m a x+2*cross m i j k a x+2*K m i j k a x:=by
  have ex:exclusive (decide (a=i)) (decide (a=j)) (decide (a=k)):=by
    by_cases u:a=i
    · simp [exclusive,u,ij,ik]
    by_cases v:a=j
    · simp [exclusive,v,Ne.symm ij,jk]
    by_cases y:a=k
    · simp [exclusive,y,Ne.symm ik,Ne.symm jk]
    simp [exclusive,u,v,y]
  let m:=unite p q w
  have key:(if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0)=K m i j k a x:=by
    simp [K,or_assoc]
  let G:=if decide (a=i) || decide (a=j) || decide (a=k) then 0 else twiceIn m a x
  have tt:G=cross m i j k a x:=by simp [G,cross,or_assoc]
  have e:=localBound _ _ _ _ _ _ _ _ _ (diff g H x a) (col x hx) (col _ (small x a hx)) ex
  dsimp only at e
  rw [←Budget79.cost,←Budget79.cost,←Budget79.cost] at e
  let B:=(if decide (a=i) then 0 else D g (switch H p) a x)+
         (if decide (a=j) then 0 else D g (switch H q) a x)+
         (if decide (a=k) then 0 else D g (switch H w) a x)
  let z:=if decide (a=i) || decide (a=j) || decide (a=k) then N m a x else 0
  change D g H a x+D g (switch H p) a x+D g (switch H q) a x+D g (switch H w) a x+N m a x
      ≤ 2*B+2*G+2*z ∧
    2*D g H a x+2*N m a x≤2*B+2*twiceIn m a x+2*G+2*z at e
  have h:B≤D g r a x+D g s a x+D g t a x:=Nat.add_le_add
    (Nat.add_le_add (limit g H r p i a x hx r0) (limit g H s q j a x hx s0))
    (limit g H t w k a x hx t0)
  unfold z at e;rw [key,tt] at e;unfold m at e
  dsimp only;omega
end Local80
end

-- phase80/Pair80.lean
section
namespace Pair80
open Core75 Shared78 Inside79 Charge79
open Pivot79 (switch)
open Budget79 (matched)
open Local80 (cross tally)
set_option maxRecDepth 5000
set_option maxHeartbeats 980000
theorem sums (g H r s t:Graph)(p q w:Mark)(i j k:Axis)
    (ij:i≠j)(ik:i≠k)(jk:j≠k)(col:∀x∈V,exclusive (p x) (q x) (w x))
    (r0:matched r H p i)(s0:matched s H q j)(t0:matched t H w k):
    let n:=volume (unite p q w)
    let L:=distance g r+distance g s+distance g t
    distance g H+distance g (switch H p)+distance g (switch H q)+distance g (switch H w)+2*n
      ≤ 2*L+sum (cross (unite p q w) i j k) ∧
    2*distance g H+10*n≤2*L+sum (cross (unite p q w) i j k)+sum (twiceIn (unite p q w)):=by
  have v:=tally g H r s t p q w i j k ij ik jk col r0 s0 t0
  have a:=Charge79.le _ _ (fun a x hx=>(v a x hx).1)
  have b:=Charge79.le _ _ (fun a x hx=>(v a x hx).2)
  simp only [plus,Charge79.times,totalD,totalN] at a b
  have d:=totalK (unite p q w) i j k
  dsimp only;omega
theorem separate (m:Mark)(i j k b:Axis)(axis:b=i∨b=j∨b=k):
    sum (cross m i j k)+Square79.arm m b≤sum (twiceIn m):=by
  have a(d:Axis):total V (cross m i j k d)+(if d=b then Square79.arm m b else 0)≤Square79.arm m d:=by
    by_cases z:d=b
    · subst d;unfold cross;simp [axis,const]
    rw [if_neg z,Nat.add_zero]
    unfold cross Square79.arm
    exact totalLe V _ _ (by intro x _;split <;>omega)
  have z:=totalLe axes _ _ (fun d _=>a d)
  rw [add,pick _ Sites75.nodup,if_pos (Sites75.member b)]at z
  exact z
theorem split (m:Mark)(i j k b:Axis)(axis:b=i∨b=j∨b=k)(cap:volume m≤32):
    sum (cross m i j k)≤2*(Gauge78.E (volume (Square79.side m b true))+
                          Gauge78.E (volume (Square79.side m b false))):=by
  have v:=Square79.halves m b
  have a:=totalI (Square79.side m b true) (by omega)
  have c:=totalI (Square79.side m b false) (by omega)
  have u:=Square79.addUp m b
  have t:=separate m i j k b axis
  omega
end Pair80
end

-- phase80/Split80.lean
section
namespace Split80
open Core75 Bound75 Shared78 Inside79 Charge79 Local80 Gauge78
open Pivot79 (switch)
set_option maxHeartbeats 1100000
set_option maxRecDepth 5300
def varies (m:Mark)(b:Axis):=0<volume (Square79.side m b true) ∧ 0<volume (Square79.side m b false)
theorem at32 (a b:Nat)(ha:0<a)(hb:0<b)(cap:a+b≤10)
    (h:a+b≤2+E a+E b)(v:5*(a+b)≤17+E (a+b)+E a+E b):a+b≤5:=by
  have test:∀x y:Fin 11,let a:=x.val;let b:=y.val
      0<a→0<b→a+b≤10→a+b≤2+E a+E b→5*(a+b)≤17+E (a+b)+E a+E b →a+b≤5:=by decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb cap h v
theorem at31 (a b:Nat)(ha:0<a)(hb:0<b)(cap:a+b≤5)(h:a+b≤1+E a+E b):
    a+b=5 ∧ min a b=1 ∧ E a+E b=4:=by
  have test:∀x y:Fin 6,let a:=x.val;let b:=y.val
      0<a→0<b→a+b≤5→a+b≤1+E a+E b→a+b=5 ∧ min a b=1 ∧ E a+E b=4:=by decide +kernel
  exact test ⟨a,by omega⟩ ⟨b,by omega⟩ ha hb cap h
structure Pendant (g H:Graph)(p q w:Mark)(i j k b:Axis):Prop where
  count:volume (unite p q w)=5
  minority:min (volume (Square79.side (unite p q w) b true))
      (volume (Square79.side (unite p q w) b false))=1
  five:sum (twiceIn (unite p q w))=10
  common:sum (cross (unite p q w) i j k)=8
  odd:allOdd H
  h0:distance g H=15
  h1:distance g (switch H p)=15
  h2:distance g (switch H q)=15
  h3:distance g (switch H w)=15
theorem variation (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t H:Graph)(p q w:Mark)
    (d:Positive79.Data i j k g r s t H p q w)(low:Empty79.low g)
    (short:distance g r+distance g s+distance g t≤32)
    (b:Axis)(dist:b=i∨b=j∨b=k)(change0:varies (unite p q w) b):
    volume (unite p q w)≤5 ∧ (distance g r+distance g s+distance g t≤31 →
      Pendant g H p q w i j k b):=by
  have m:=d.localCost
  have z:=Pair80.sums g H r s t p q w i j k ij ik jk d.ex (Positive79.recover _ _ _ _ d.fit1)
    (Positive79.recover _ _ _ _ d.fit2) (Positive79.recover _ _ _ _ d.fit3)
  dsimp only at z
  have v:=totalI (unite p q w) (by omega)
  have eq:=Square79.halves (unite p q w) b
  have bound:=Pair80.split (unite p q w) i j k b dist (by omega)
  have l:=low H d.odd
  have l1:=low _ (Pivot79.oddSwitch H p d.odd)
  have l2:=low _ (Pivot79.oddSwitch H q d.odd)
  have l3:=low _ (Pivot79.oddSwitch H w d.odd)
  obtain ⟨a,c⟩:=change0
  have n:=at32 _ _ a c (by omega) (by omega) (by rw [eq];omega)
  refine ⟨by omega,?_⟩
  intro weak
  obtain ⟨q0,v0,e0⟩:=at31 _ _ a c n (by omega)
  have five:volume (unite p q w)=5:=by omega
  rw [five] at v
  change sum (twiceIn (unite p q w))≤10 at v
  exact ⟨five,v0,by omega,by omega,d.odd,by omega,by omega,by omega,by omega⟩
end Split80
end

-- phase80/Confine80.lean
section
namespace Confine80
open Core75 Fold75 Repair75 Bound75 Shared78 Charge79 Inside79 Gauge78 Positive79
set_option maxRecDepth 5800
set_option maxHeartbeats 890000
theorem data (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(g r s t:Graph)
    (ro:oddShores r i)(so:oddShores s j)(to':oddShores t k)
    (u:Mark)(a1:potential i j (diff r s) u)(b1:volume u≤10)
    (c1:3*volume u≤part (common i j) (diff r s))
    (short2:part (common i k) (diff r t)≤31)
    (short3:part (common j k) (diff s t)≤31):
    ∃H p q w,Data i j k g r s t H p q w ∧
      (∀x∈V,u x=true→unite p q w x=true):=by
  obtain ⟨v,a2,b2,c2⟩:=Cut79.choose _ _ ik r t ro to' short2
  obtain ⟨w,a3,b3,c3⟩:=Cut79.choose _ _ jk s t so to' short3
  obtain ⟨col,H,o,x,y,z⟩:=Pivot79.gauge i j k ij ik jk r s t u v w a1 a2 a3 b1 b2 b3 ro so to'
  obtain ⟨e,f⟩:=count _ _ _ _ _ _ col
  have l:=Cut79.bound _ _ ij g r s
  have m:=Cut79.bound _ _ ik g r t
  have n:=Cut79.bound _ _ jk g s t
  obtain ⟨c,d⟩:=Budget79.total g H r s t _ _ _ i j k ij ik jk e (recover _ _ _ _ x)
     (recover _ _ _ _ y) (recover _ _ _ _ z) (by omega)
  refine ⟨H,_,_,_,⟨o,e,x,y,z,by omega,by omega,c,d⟩,?_⟩
  intro y hY hit
  have h:=(col y hY).2.2.2.1
  rw [hit]at h
  have test:∀a b c:Bool,true=(a^^b)→(a||b||c)=true:=by decide +kernel
  exact test _ _ _ h
def stable (m:Mark)(b:Axis):=∀x∈V,m x=true→∀y∈V,m y=true→x.testBit b.val=y.testBit b.val
theorem fix (m:Mark)(b:Axis)(fixed:¬Split80.varies m b):stable m b:=by
  have z(x:Nat)(hx:x∈V)(mx:m x=true):0<volume (Square79.side m b (x.testBit b.val)):=by
    have t:=Sites75.one V List.nodup_range x hx (fun y=>(Square79.side m b (x.testBit b.val) y).toNat)
    change _ ≤ volume (Square79.side m b (x.testBit b.val)) at t
    simp only [Square79.side,mx,beq_self_eq_true,Bool.true_and,Bool.toNat_true] at t
    omega
  intro x vx px y vy py
  have l:=z x vx px
  have r:=z y vy py
  unfold Split80.varies at fixed
  cases h:x.testBit b.val <;>cases e:y.testBit b.val <;> simp only [h,e] at * <;>omega
def noPendant (g:Graph)(R:Axis→Graph):=∀i j k,i≠j→i≠k→j≠k→
  distance g (R i)+distance g (R j)+distance g (R k)=31→
  ∀H p q w,Data i j k g (R i) (R j) (R k) H p q w →
  ∀b,b=i∨b=j∨b=k→¬Split80.Pendant g H p q w i j k b
theorem confine (g:Graph)(R:Axis→Graph)(rp:Empty79.repairs g R)(lo:Empty79.low g)(obs:noPendant g R)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)
    (L:distance g (R i)+distance g (R j)+distance g (R k)=31)
    (f:Mark)(pf:potential i j (diff (R i) (R j)) f)(small:volume f≤10)
    (size:3*volume f≤part (common i j) (diff (R i) (R j))):
    ∀b,b=i∨b=j∨b=k→stable f b:=by
  have c:=Cut79.bound _ _ ik g (R i) (R k)
  have d:=Cut79.bound _ _ jk g (R j) (R k)
  obtain ⟨H,p,q,w,z,sub⟩:=data _ _ _ ij ik jk g _ _ _ (rp i).2 (rp j).2 (rp k).2
    f pf small size (by omega) (by omega)
  intro b hb
  have no:¬Split80.varies (unite p q w) b:=by
    intro vary
    have v:=Split80.variation _ _ _ ij ik jk _ _ _ _ _ _ _ _ z lo (by omega) b hb vary
    exact obs _ _ _ ij ik jk L _ _ _ _ z b hb (v.2 (by omega))
  intro x hx p0 y hy q0
  exact fix _ _ no _ hx (sub _ hx p0) _ hy (sub _ hy q0)
end Confine80
end

-- phase80/Dim80.lean
section
namespace Dim80
open Core75 Bound75 Shared78 Inside79 Confine80
theorem bits(x y:Nat)(hx:x∈V)(hy:y∈V)(all:∀a:Axis,x.testBit a.val=y.testBit a.val):x=y:=by
  apply Nat.eq_of_testBit_eq
  intro a;by_cases z:a<8
  · exact all ⟨a,z⟩
  have b:256≤2^a:=Nat.pow_le_pow_right (by decide :0<2) (show 8≤a by omega)
  have v:x<256:=List.mem_range.mp hx
  have w:y<256:=List.mem_range.mp hy
  have t(o:Nat)(h:o<2^a):o.testBit a=false:=Nat.testBit_lt_two_pow h
  rw [t x (by omega),t y (by omega)]
theorem singleton (m:Mark)(st:∀a,stable m a):volume m≤1:=by
  by_cases z:∃x∈V,m x=true
  · obtain ⟨x,hx,mx⟩:=z
    have q(y:Nat)(hy:y∈V):(m y).toNat≤if y=x then 1 else 0:=by
      cases p:m y
      · exact Nat.zero_le _
      have eq:=bits y x hy hx (fun a=>st a y hy p x hx mx)
      simp [eq]
    have e:=totalLe V _ _ q
    rw [pick V List.nodup_range,if_pos hx]at e
    exact e
  have eq(y:Nat)(hy:y∈V):(m y).toNat=0:=by
    cases p:m y
    · rfl
    exact (z ⟨y,hy,p⟩).elim
  unfold volume;rw [totalCong _ _ _ eq,const];omega
theorem two (m:Mark)(b:Axis)(st:∀a,a≠b→stable m a):volume m≤2:=by
  have q(t:Bool):volume (Square79.side m b t)≤1:=by
    apply singleton
    intro a x hx hit y hy hiy
    have u:m x=true∧x.testBit b.val=t:=by simpa [Square79.side]using hit
    have v:m y=true∧y.testBit b.val=t:=by simpa [Square79.side]using hiy
    by_cases e:a=b
    · subst a;exact u.2.trans v.2.symm
    exact st a e _ hx u.1 _ hy v.1
  have z:=Square79.halves m b
  have x:=q true;have y:=q false;omega
end Dim80
end

-- phase80/Nine80.lean
section
namespace Nine80
open Core75 Bound75 Repair75 Inside79 Shared78 Columns79 Empty79 Confine80
set_option maxHeartbeats 900000
set_option maxRecDepth 5700
theorem compare (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)
    (i j k:Axis)(ij:i≠j)(ik:i≠k)(jk:j≠k)(f:Mark)
    (pf:potential i j (diff (R i) (R j)) f)
    (h:d g R i+d g R j+d g R k+volume f<64):15≤d g R j+colCost g (R i) j+volume f:=by
  let B:=stitch (R i) (R j) j f
  obtain ⟨s,t⟩:=shores _ _ _ _ _ pf (rp i).2 (rp j).2
  have x:=cost g (R i) (R j) i j f
  have e:=BaseTri78.parts i j ij g (R i)
  rw [BaseTri78.kept _ _ _ (rp i).1]at e
  unfold d colCost at *
  rcases uniform B i j ij s t with odd|evenH
  · have z:=lo B odd;unfold B at z;omega
  have op:=Zero79.opposite i j ij B (R k) evenH (fun x hx=>(rp k).2 _ (List.mem_range.mp hx) i j ij ik jk)
  have l:=triangle B (R k) g axes
  simp only [distEq]at l
  unfold B at op l
  omega
theorem few (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)(obs:noPendant g R)
    (i j b:Axis)(ij:i≠j)(same:∀k,k≠i→k≠j→k≠b→d g R i+d g R j+d g R k=31):
    ∃f,potential i j (diff (R i) (R j)) f ∧ volume f≤2 ∧
      (∀a,a≠b→stable f a) ∧ 15≤d g R j+colCost g (R i) j+volume f:=by
  obtain ⟨k,ki,kj,kb,_⟩:=Sum79.outside4 i j b b
  have hits:=same k ki kj kb
  have c:=Cut79.bound _ _ ij g (R i) (R j)
  obtain ⟨f,h,size,cap⟩:=Cut79.choose i j ij _ _ (rp i).2 (rp j).2 (by unfold d at hits;omega)
  have fix(a:Axis)(t:a≠i)(u:a≠j)(v:a≠b):=confine g R rp lo obs i j a ij (Ne.symm t) (Ne.symm u)
    (same a t u v) f h size cap
  have z(a:Axis)(ab:a≠b):stable f a:=by
    by_cases e:a=i
    · exact fix k ki kj kb a (.inl e)
    by_cases q:a=j
    · exact fix k ki kj kb a (.inr (.inl q))
    exact fix a e q ab a (.inr (.inr rfl))
  exact ⟨f,h,Dim80.two _ _ z,z,compare g R rp lo _ _ _ ij (Ne.symm ki) (Ne.symm kj) f h (by omega)⟩
theorem nine (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)(obs:noPendant g R)
    (i b:Axis)(ib:i≠b)(scores:∀a,a≠i→a≠b→d g R a=11):d g R i≠9:=by
  intro nine
  have each(a:Axis)(ha:a∈common i b):2≤colCost g (R i) a:=by
    obtain ⟨ai,ab⟩:=(memCommon _ _ _).mp ha
    have x:=scores a ai ab
    obtain ⟨f,_,v,_,y⟩:=few g R rp lo obs _ _ b (Ne.symm ai) (by
      intro c ci _ cb;rw [nine,x,scores c ci cb])
    omega
  have t:=totalLe _ _ _ each
  rw [const,Common78.size _ _ ib]at t
  change 6*2≤part (common i b) (diff g (R i)) at t
  have q:=BaseTri78.parts i b ib g (R i)
  unfold d at nine
  omega
end Nine80
end

-- phase80/Pattern80.lean
section
namespace Pattern80
open Core75 Bound75 Shared78 Sum79
set_option maxHeartbeats 800000
def all31(w:Axis→Nat):=∀i j k:Axis,i≠j→i≠k→j≠k→31≤w i+w j+w k
def one10(w:Axis→Nat):=∃i:Axis,w i=10 ∧ ∀a,a≠i→w a=11
def two10(w:Axis→Nat):=∃i j b:Axis,i≠j∧i≠b∧j≠b∧w i=10∧w j=10∧
    11≤w b∧w b≤12∧∀a,a≠i→a≠j→a≠b→w a=11
def one9(w:Axis→Nat):=∃i b:Axis,i≠b∧w i=9∧∀a,a≠i→a≠b→w a=11
theorem classify (w:Axis→Nat)(minima:all31 w)(cap:total axes w≤87):
    one9 w ∨ one10 w ∨ two10 w:=by
  have some:∃i:Axis,w i≤10:=by
    apply Classical.byContradiction;intro no
    have m(a:Axis):11≤w a:=by
      have t:¬w a≤10:=fun v=>no ⟨a,v⟩
      omega
    have q:=totalLe axes _ _ (fun a _=>m a)
    rw [const]at q;change 8*11≤total axes w at q;omega
  obtain ⟨i,hi⟩:=some
  have short(j:Axis)(ij:i≠j)(heavy:∀a,a≠i→a≠j→12≤w a):False:=by
    obtain ⟨k,ki,kj,_⟩:=outside4 i j i j
    have v:=minima _ _ _ ij (Ne.symm ki) (Ne.symm kj)
    have h:=collect _ _ _ ij (Ne.symm ki) (Ne.symm kj) w 12 (fun a ai aj _=>heavy a ai aj)
    omega
  have sec:∃j:Axis,i≠j∧w j≤11∧(∀a,a≠i→a≠j→11≤w a):=by
    by_cases p:∃j:Axis,i≠j∧w j≤10
    · obtain ⟨j,ij,hj⟩:=p
      exact ⟨j,ij,by omega,fun a ai aj=>by have z:=minima i j a ij (Ne.symm ai) (Ne.symm aj);omega⟩
    have t(a:Axis)(ai:a≠i):11≤w a:=by
      have :¬w a≤10:=fun z=>p ⟨a,Ne.symm ai,z⟩
      omega
    by_cases u:∃j:Axis,i≠j∧w j≤11
    · obtain ⟨j,ij,hj⟩:=u
      exact ⟨j,ij,hj,fun a ai _=>t a ai⟩
    obtain ⟨j,ji,_⟩:=outside4 i i i i
    exact (short j (Ne.symm ji) (fun a ai _=>by
      have :¬w a≤11:=fun z=>u ⟨a,Ne.symm ai,z⟩
      omega)).elim
  obtain ⟨j,ij,hj,lower⟩:=sec
  have both:20≤w i+w j:=by
    by_cases s:20≤w i+w j
    · exact s
    exact (short j ij (fun a ai aj=>by have t:=minima _ _ _ ij (Ne.symm ai) (Ne.symm aj);omega)).elim
  have bd(a:Axis)(ai:a≠i)(aj:a≠j):w i+w j+w a≤32:=by
    have e:=collect _ _ _ ij (Ne.symm ai) (Ne.symm aj) w 11 (fun b u v _=>lower b u v)
    omega
  have special:∃b:Axis,b≠i∧b≠j∧∀a,a≠i→a≠j→a≠b→w a=11:=by
    by_cases p:∃b:Axis,b≠i∧b≠j∧12≤w b
    · obtain ⟨b,bi,bj,hb⟩:=p
      let L:=Pivot79.outside i j b
      have q:(i::j::b::L).Perm axes:=(Large79.splitAxes _ _ _ ij (Ne.symm bi) (Ne.symm bj)).2.2.2
      have e:=Large79.reordering q w
      change w i+(w j+(w b+total L w))=total axes w at e
      have len:=q.length_eq
      change L.length+1+1+1=8 at len
      have low(a:Axis)(ah:a∈L):11≤w a:=by
        have f:a≠i∧a≠j∧a≠b:=by simpa [L,Pivot79.outside,Sites75.member]using ah
        exact lower _ f.1 f.2.1
      refine ⟨b,bi,bj,fun a ai aj ab=>?_⟩
      have mem:a∈L:=by simp [L,Pivot79.outside,Sites75.member,ai,aj,ab]
      exact (Fine79.saturated L _ _ low (by rw [const];omega) a mem).symm
    obtain ⟨b,bi,bj,_⟩:=outside4 i j i j
    exact ⟨b,bi,bj,fun a ai aj _=>by
      have m:=lower a ai aj
      have z:¬12≤w a:=fun u=>p ⟨a,ai,aj,u⟩
      omega⟩
  obtain ⟨b,bi,bj,hb⟩:=special
  by_cases nine:w i=9
  · left;refine ⟨i,b,Ne.symm bi,nine,fun a ai ab=>?_⟩
    by_cases z:a=j
    · rw [z];omega
    exact hb a ai z ab
  right
  have z:=bd b bi bj
  have l:=lower b bi bj
  by_cases ten:w j=10
  · exact .inr ⟨i,j,b,ij,Ne.symm bi,Ne.symm bj,by omega,ten,l,by omega,hb⟩
  left
  refine ⟨i,by omega,fun a ai=>?_⟩
  by_cases eq:a=j
  · rw [eq];omega
  have t:=lower a ai eq
  have h:=bd a ai eq
  omega
end Pattern80
end

-- phase80/Total80.lean
section
namespace Total80
open Core75 Bound75 Shared78 Inside79 Empty79 Columns79 Project80 Confine80
set_option maxHeartbeats 880000
set_option maxRecDepth 4800
def sole (g:Graph)(R:Axis→Graph)(i:Axis):=d g R i=10 ∧ ∀a,a≠i→d g R a=11
def singles (g:Graph)(R:Axis→Graph)(i:Axis):=
  total (plane i) (fun a=>if colCost g (R i) a=1 then 1 else 0)
-- External input TEN, SINGLE and the three short-pivot cases of two/.
def smallPivots (g:Graph)(R:Axis→Graph):=∀i,sole g R i→∀j,i≠j→
    ∃f,potential i j (diff (R i) (R j)) f ∧ volume f≤3
def starTest (g:Graph)(R:Axis→Graph):=∀i,sole g R i→singles g R i<4
def pairTest (g:Graph)(R:Axis→Graph):=∀i j b,i≠j→i≠b→j≠b→d g R i=10→d g R j=10→
    (∀a,a≠i→a≠j→a≠b→d g R a=11)→
    ∀f,potential i j (diff (R i) (R j)) f→volume f≤2→(∀a,a≠b→stable f a)→False
theorem single (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)(small:smallPivots g R)
    (i:Axis)(s:sole g R i):4≤singles g R i:=by
  let z:=fun a:Axis=>if colCost g (R i) a=1 then 1 else 0
  have a(j:Axis)(hj:j∈plane i):2≤colCost g (R i) j+z j:=by
    have ji:=((memCommon _ _ _).mp hj).1
    obtain ⟨f,p,t⟩:=small i s j (Ne.symm ji)
    obtain ⟨k,ki,kj,_⟩:=Sum79.outside4 i j i j
    have x:=s.1;have y:=s.2 j ji;have u:=s.2 k ki
    have c:=Nine80.compare g R rp lo _ _ _ (Ne.symm ji) (Ne.symm ki) (Ne.symm kj) f p (by omega)
    unfold z;split <;>omega
  have b:=totalLe (plane i) _ _ a
  rw [const,seven,add] at b
  change 7*2≤part (plane i) (diff g (R i))+singles g R i at b
  have c:=parts g (R i) i
  have eq:distance g (R i)=10:=s.1
  omega
theorem bound (g:Graph)(R:Axis→Graph)(rp:repairs g R)(lo:low g)
    (ext:excluded g R)(scarce:Tied80.scarce g)(obs:noPendant g R)
    (small:smallPivots g R)(star:starTest g R)(pair:pairTest g R):
    88≤total axes (d g R) ∧ (Totals79.someTie g R→98≤total axes (d g R)):=by
  have h:=Tied80.tied g R rp lo ext scarce
  refine ⟨?_,h⟩
  by_cases cap:total axes (d g R)≤87
  · have u:Pattern80.all31 (d g R):=by
      intro i j k ij ik jk
      have low:=Sum79.thirty g R rp lo _ _ _ ij ik jk
      by_cases t:ties g R i j k
      · have z:=h ⟨i,j,k,ij,ik,jk,t⟩
        omega
      unfold ties at t;omega
    rcases Pattern80.classify (d g R) u cap with ⟨i,b,ib,v,a⟩|⟨i,q⟩|⟨i,j,b,ij,ib,jb,v,w,_,_,a⟩
    · exact ((Nine80.nine _ _ rp lo obs _ _ ib a) v).elim
    · have x:=single _ _ rp lo small i q
      have y:=star i q
      omega
    obtain ⟨f,p,x,y,_⟩:=Nine80.few _ _ rp lo obs i j b ij (fun k ki kj kb=>by rw [v,w,a k ki kj kb])
    exact (pair _ _ _ ij ib jb v w a _ p x y).elim
  omega
end Total80
end

-- phase80/Defect80.lean
section
namespace Defect80
open Core75 Fold75 Shared78 Degree75
set_option maxRecDepth 4400
set_option maxHeartbeats 800000
def defect (g:Graph)(a b:Axis)(x:Nat):=if a=b then 0 else (even (shape (on g) a b x)).toNat
theorem swap (g:Graph)(a b:Axis)(x:Nat):defect g a b x=defect g b a x:=by
  have test:∀x y z w:Bool,even (x,y,z,w)=even (z,w,x,y):=by decide +kernel
  by_cases ab:a=b
  · simp [ab]
  unfold defect;rw [if_neg ab,if_neg (Ne.symm ab)]
  unfold shape;rw [test]
theorem move (g:Graph)(a b:Axis)(x:Nat):defect g a b (step x b)=defect g a b x:=by
  have test:∀x y z w:Bool,even (x,y,z,w)=even (y,x,z,w):=by decide +kernel
  unfold defect shape
  rw [twice,commute x b a,same g x b,same g (step x a) b,test]
def term (g H:Graph)(a b:Axis)(x:Nat):=if diff g H x a then defect g a b x else 0
theorem square (g H:Graph)(ho:allOdd H)(a b:Axis)(x:Nat)(hx:x∈V):
    defect g a b x≤term g H a b x+term g H a b (step x b)+
      term g H b a x+term g H b a (step x a):=by
  unfold term;rw [move,move,swap g b a x]
  by_cases n:a=b
  · simp [defect,n]
  have e:=ho x hx a b n
  have key:∀u v w z U V W Z:Bool,even (U,V,W,Z)=false →
     let t:=(even (u,v,w,z)).toNat
     t≤(if u^^U then t else 0)+(if v^^V then t else 0)+
       (if w^^W then t else 0)+(if z^^Z then t else 0):=by decide +kernel
  unfold defect;rw [if_neg n]
  exact key _ _ _ _ _ _ _ _ e
def incident (g:Graph)(a:Axis)(x:Nat):=total axes fun b=>defect g a b x
def scaled (g:Graph):=total axes fun a=>total V (incident g a)
theorem count (g H:Graph)(ho:allOdd H):
    scaled g≤4*Charge79.sum (fun a x=>if diff g H x a then incident g a x else 0):=by
  let t:=fun a b=>total V (term g H a b)
  have ab(a b:Axis):total V (defect g a b)≤2*t a b+2*t b a:=by
    have q:=totalLe V _ _ (square g H ho a b)
    rw [add,add,add,repeatSum,repeatSum] at q
    unfold t;omega
  let pair:=fun (h:Axis→Axis→Nat)=>total axes fun a=>total axes (h a)
  have z:pair (fun a b=>total V (defect g a b))≤pair (fun a b=>2*t a b+2*t b a):=
    totalLe _ _ _ (fun a _=>totalLe _ _ _ (fun b _=>ab a b))
  have left:pair (fun a b=>total V (defect g a b))=scaled g:=by
    apply totalCong;intro a _;exact swapTotals _ _ _
  have flip:pair (fun a b=>t b a)=pair t:=swapTotals _ _ _
  have right:pair t=Charge79.sum (fun a x=>if diff g H x a then incident g a x else 0):=by
    unfold pair Charge79.sum t;apply totalCong;intro a _
    rw [swapTotals];apply totalCong;intro x _
    unfold term incident;split <;>simp_all only [Bool.false_eq_true,↓reduceIte,const,Nat.mul_zero]
  rw [left]at z
  simp only [pair,add,scale]at z
  change scaled g≤2*pair t+2*pair (fun a b=>t b a)at z
  rw [flip,right]at z
  omega
theorem edge (g H:Graph)(ho:allOdd H)(D:8*53≤scaled g)(T:distance g H≤15):
    ∃a:Axis,∃x∈V,diff g H x a=true ∧ 4≤incident g a x:=by
  apply Classical.byContradiction;intro no
  have t(a:Axis)(x:Nat)(hx:x∈V):
      (if diff g H x a then incident g a x else 0)≤3*Charge79.D g H a x:=by
    cases e:diff g H x a
    · simp
    have z:¬4≤incident g a x:=fun zz=>no ⟨a,x,hx,e,zz⟩
    simp [Charge79.D,e];omega
  have z:=Charge79.le _ _ t
  rw [Charge79.times,Charge79.totalD]at z
  have w:=count g H ho;omega
end Defect80
end

-- phase80/Ledger80.lean
section

namespace Ledger80
open Core75 Fold75 Shared78
set_option maxHeartbeats 900000
set_option maxRecDepth 4800

/-- The odd squares of the edit word are exactly the even squares of g. -/
def represents (g W : Graph) :=
  ∀ x ∈ V, ∀ a b : Axis, a ≠ b →
    even (shape (on g) a b x) = !(even (shape (on W) a b x))

def xorWord (g W : Graph) : Graph := fun e => g e ^^ W e

theorem edits (g W : Graph) : diff g (xorWord g W) = on W := by
  funext x a
  have k : ∀ u v : Bool, (u ^^ (u ^^ v)) = v := by decide +kernel
  exact k _ _

theorem parity (g W : Graph) : allOdd (xorWord g W) ↔ represents g W := by
  have k : ∀ u v w z U V W Z : Bool,
      even (u^^U,v^^V,w^^W,z^^Z)=false ↔
        even (u,v,w,z) = !(even (U,V,W,Z)) := by decide +kernel
  constructor
  · intro p x hx a b ne
    exact (k _ _ _ _ _ _ _ _).mp (p x hx a b ne)
  · intro p x hx a b ne
    exact (k _ _ _ _ _ _ _ _).mpr (p x hx a b ne)

theorem cost (g W : Graph) : distance g (xorWord g W) = edgeCount W := by
  rw [← distEq, edits]
  rfl

theorem repair (g W : Graph) (p : represents g W) (sz : edgeCount W = 15) :
    allOdd (xorWord g W) ∧ distance g (xorWord g W) = 15 ∧
      diff g (xorWord g W) = on W :=
  ⟨(parity g W).mpr p, (cost g W).trans sz, edits g W⟩

def nearest (g H : Graph) :=
  allOdd H ∧ ∀ J, allOdd J → distance g H ≤ distance g J

theorem closest (g W : Graph) (p : represents g W) (sz : edgeCount W = 15)
    (lo : Empty79.low g) : nearest g (xorWord g W) := by
  obtain ⟨o,d,_⟩ := repair g W p sz
  exact ⟨o,fun J oddJ => by rw [d]; exact lo J oddJ⟩

/-- External rejection of a physical edit word, with no profile restriction. -/
def rejected (W : Graph) := ∀ g H : Graph, free g → edgeCount g = 683 →
    Defect80.scaled g = 8*53 → nearest g H → distance g H = 15 → diff g H = on W → False

theorem exclusion (g W : Graph) (hg : free g) (size : edgeCount g = 683)
    (D : Defect80.scaled g = 8*53) (lo : Empty79.low g) (sz : edgeCount W = 15)
    (nativeReject : rejected W) : ¬ represents g W := by
  intro p
  obtain ⟨_,d,e⟩ := repair g W p sz
  exact nativeReject g (xorWord g W) hg size D (closest g W p sz lo) d e

/-- At an edited edge an even word square has two or four edits.
    Each transverse direction accounts for one such square at most. -/
def loss (W : Graph) (a : Axis) (x : Nat) := Defect80.incident W a x

theorem complementary (g W : Graph) (p : represents g W) (a : Axis)
    (x : Nat) (hx : x ∈ V) : Defect80.incident g a x + loss W a x = 7 := by
  have card : ∀ i : Axis, total axes (fun b => if i=b then 0 else 1) = 7 := by
    decide +kernel
  unfold loss Defect80.incident
  rw [← add, ← card a]
  apply totalCong
  intro b _
  unfold Defect80.defect
  by_cases ne : a=b
  · simp [ne]
  rw [if_neg ne, if_neg ne, if_neg ne, p x hx a b ne]
  cases even (shape (on W) a b x) <;> rfl

def occurs (W : Graph) (k : Nat) :=
  ∃a : Axis, ∃x ∈ V, on W x a = true ∧ loss W a x = k

def minimum (W : Graph) (k : Nat) :=
  occurs W k ∧ ∀ t, occurs W t → k ≤ t

theorem minimumLoss (g W : Graph) (p : represents g W)
    (sz : edgeCount W = 15) (D : 8*53 ≤ Defect80.scaled g)
    (noZero : ¬ occurs W 0) : minimum W 1 ∨ minimum W 2 ∨ minimum W 3 := by
  obtain ⟨o,d,e⟩ := repair g W p sz
  obtain ⟨a,x,hx,sel,m⟩ := Defect80.edge g _ o D (by omega)
  rw [e] at sel
  have q := complementary g W p a x hx
  have L : occurs W (loss W a x) := ⟨a,x,hx,sel,rfl⟩
  have lift (k : Nat) (nk : ¬ occurs W k) (t : Nat) (h : occurs W t) : t ≠ k :=
    fun eq => nk (eq ▸ h)
  by_cases h1 : occurs W 1
  · exact .inl ⟨h1,fun t h => by have := lift 0 noZero t h; omega⟩
  by_cases h2 : occurs W 2
  · exact .inr (.inl ⟨h2,fun t h => by
      have := lift 0 noZero t h
      have := lift 1 h1 t h
      omega⟩)
  have lower (t : Nat) (h : occurs W t) : 3 ≤ t := by
    have := lift 0 noZero t h
    have := lift 1 h1 t h
    have := lift 2 h2 t h
    omega
  have t := lower _ L
  have eq : loss W a x = 3 := by omega
  exact .inr (.inr ⟨eq ▸ L, lower⟩)

end Ledger80
end

-- phase81/Projected81.lean
section

namespace Projected81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Orbit78 Boundary78
set_option maxHeartbeats 900000
set_option maxRecDepth 4900

def mark (g H:Graph)(i:Axis):=fun x=>diff g H x i
theorem equalBit (g H:Graph)(i:Axis)(x:Nat):mark g H i (step x i)=mark g H i x:=by
  simp [mark,diff,same]
theorem nd (i:Axis):(i::plane i).Nodup:=by
  apply List.nodup_cons.mpr
  exact ⟨by simp [plane],Sites75.nodup.filter _⟩

theorem side (f:Nat→Bool)(i:Axis)(tie:∀x,f (step x i)=f x)(x:Nat)(hx:x∈V):
    2*ct (plane i) f x=volume f:=by
  let l:=i::plane i
  have a:=limited l (nd i) x hx (fun y=>(f y).toNat)
  have b:=limited l (nd i) x hx (fun y=>(!f y).toNat)
  have pair(t:Bool):t.toNat+(!t).toNat=1:=by cases t <;>rfl
  have n:l.length=8:=by simp [l,seven]
  have c:ct l f x+ct l (fun y=> !f y) x=256:=by
    unfold ct;rw [←mix];simp only [pair,Orbit78.uniform,n]
  have d:volume f+volume (fun y=> !f y)=256:=by
    unfold volume;rw [←add];simp only [pair,const];rfl
  change ct l f x≤volume f at a
  change ct l (fun y=> !f y) x≤volume (fun y=> !f y) at b
  have t:ct (plane i) f (step x i)=ct (plane i) f x:=by
    unfold ct;rw [←shift];simp only [tie]
  have u:ct l f x=ct (plane i) f x+ct (plane i) f (step x i):=rfl
  omega

theorem boundary (g H:Graph)(i:Axis):
    2*Boundary80.p (colCost g H i)≤part (plane i) (slope (mark g H i)):=by
  let f:=mark g H i
  have size:volume f=2*colCost g H i:=Columns79.price g H i
  have a(x:Nat)(hx:x∈V):2*Boundary80.p (colCost g H i)≤bd (plane i) f x:=by
    have h:=side f i (equalBit g H i) x hx
    have e:ct (plane i) f x=colCost g H i:=by omega
    rw [←e];exact Boundary80.lower7 _ _ (seven i) _
  have w:=totalLe V _ _ a
  simp only [const,bd,times,seven,Boundary78.double] at w
  change 256*(2*Boundary80.p (colCost g H i))≤128*(2*part (plane i) (slope (mark g H i))) at w
  omega

end Projected81
end

-- phase81/Budget81.lean
section

namespace Budget81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Defect80
set_option maxHeartbeats 1400000
set_option maxRecDepth 4900

-- Count a projected edge once per corner. The cut is measured on both copies.
def slots (i:Axis)(q:Axis→Nat→Nat):=total (plane i) fun a=>total V (q a)
def crossing (g:Graph)(i:Axis):=slots i (defect g i)
def overlap (c a b:Bool):=if c then (a && b) else (a || b)
def waste (g H:Graph)(i:Axis)(a:Axis)(x:Nat):=
    (overlap (slope (mark g H i) x a) (diff g H x a) (diff g H (step x i) a)).toNat

theorem localEq (g H:Graph)(i a:Axis)(p:a∈plane i)(x:Nat)(hx:x∈V)(ho:allOdd H):
    defect g i a x + Charge79.D g H a x + Charge79.D g H a (step x i) =
    (slope (mark g H i) x a).toNat + 2*waste g H i a x:=by
  have ne:=Ne.symm ((memCommon i i a).mp p).1
  have test:∀u v w z U V W Z:Bool,even (U,V,W,Z)=false →
      let c:=(u^^U)^^(v^^V)
      let a:=w^^W
      let b:=z^^Z
      (even (u,v,w,z)).toNat+a.toNat+b.toNat=c.toNat+2*(overlap c a b).toNat:=by decide +kernel
  unfold defect;rw [if_neg ne]
  exact test _ _ _ _ _ _ _ _ (ho _ hx i a ne)

theorem balance (g H:Graph)(i:Axis)(ho:allOdd H):
    crossing g i + 4*part (plane i) (diff g H) =
    2*part (plane i) (slope (mark g H i))+2*slots i (waste g H i):=by
  let f:=mark g H i
  have h(a:Axis)(ha:a∈plane i):
      total V (defect g i a)+4*colCost g H a=
      total V (fun x=>(slope f x a).toNat)+2*total V (waste g H i a):=by
    have z:=totalCong V _ _ (fun x hx=>localEq g H i a ha x hx ho)
    rw [add,add,add,scale,repeatSum]at z
    have v:=Columns79.price g H a
    change total V (Charge79.D g H a)=_ at v
    rw [v]at z
    unfold f;omega
  have w:=totalCong (plane i) _ _ h
  rw [add,add,scale,scale,swapTotals (plane i) V (fun a x=>(slope f x a).toNat)]at w
  change crossing g i+4*part (plane i) (diff g H)=total V (Boundary78.rate (plane i) f)+_ at w
  rw [Boundary78.double]at w
  exact w

theorem price (g H:Graph)(i:Axis)(ho:allOdd H):
    4*(Boundary80.p (colCost g H i)+colCost g H i)+2*slots i (waste g H i) ≤
      crossing g i+4*distance g H:=by
  have a:=balance g H i ho
  have b:=parts g H i
  have c:=boundary g H i
  omega

theorem short (g H:Graph)(i:Axis)(ho:allOdd H)(T:distance g H≤15)(small:crossing g i≤4*13):
    colCost g H i≤4:=by
  have a:=parts g H i
  have b:=price g H i ho
  have test:∀k:Fin 16,Boundary80.p k.val+k.val≤28→k.val≤4:=by decide +kernel
  have q:Boundary80.p (colCost g H i)+colCost g H i≤28:=by omega
  exact test ⟨colCost g H i,by omega⟩ q

theorem nine (g H:Graph)(i:Axis)(ho:allOdd H)(T:distance g H=15)(v:crossing g i=36):
    let z:=colCost g H i
    let u:=slots i (waste g H i)
    z≤4 ∧ (z=4→u=0) ∧ (z=3→u≤8) ∧ (z=2→u≤20) :=by
  have a:=short g H i ho (by omega) (by omega)
  have b:=price g H i ho
  have t:Boundary80.p 2=12 ∧ Boundary80.p 3=17 ∧ Boundary80.p 4=20:=by decide +kernel
  refine ⟨a,?_,?_,?_⟩ <;> intro h <;> rw [h] at b <;> omega

end Budget81
end

-- phase81/Star81.lean
section
namespace Star81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81
open Pivot79 (switch oddSwitch onSwitch)
open Charge79 (D)
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
def dot (x:Nat):=fun y:Nat=>decide (y=x)
def star (H:Graph)(x:Nat):=switch H (dot x)
def cost (g H:Graph)(x:Nat):=total axes fun i=>D g H i x

theorem col (g H:Graph)(i:Axis)(x:Nat)(hx:x∈V):
    colCost g (star H x) i+2*D g H i x=colCost g H i+1:=by
  let F:=fun k y:Nat=>(if y=x then k else 0)+(if y=step x i then k else 0)
  have c(k:Nat):total V (F k)=2*k:=by
    unfold F;rw [add,pick V List.nodup_range x (fun _=>k),pick V List.nodup_range (step x i) (fun _=>k),if_pos hx,if_pos (small x i hx)];omega
  have ne:=Sites75.stepNe x i
  have b(y:Nat):D g (star H x) i y+F (2*D g H i x) y = D g H i y+F 1 y:=by
    unfold star D diff
    rw [onSwitch]
    by_cases p:y=x
    · subst y
      simp [F,slope,dot,ne,Ne.symm ne]
      cases on g x i <;>cases on H x i <;>decide
    by_cases q:y=step x i
    · subst y
      simp [F,slope,dot,twice,same,ne,Ne.symm ne]
      cases on g x i <;>cases on H x i <;>decide
    have h:step y i≠x:=by intro e; apply q; rw [←e,twice]
    simp [F,slope,dot,p,q,h]
  have h:=totalCong V _ _ (fun y _=>b y)
  rw [add,c,add,c] at h
  change Slot79.edits g (star H x) i+_=Slot79.edits g H i+_ at h
  rw [Columns79.price,Columns79.price] at h
  omega

theorem price (g H:Graph)(x:Nat)(hx:x∈V):
    distance g (star H x)+2*cost g H x=distance g H+8:=by
  have s:=totalCong axes _ _ (fun i _=>col g H i x hx)
  rw [add,add,scale,const]at s
  change part axes (diff g (star H x))+2*cost g H x=part axes (diff g H)+8 at s
  rw [distEq,distEq]at s
  exact s

def nearest (g H:Graph):=allOdd H ∧ ∀ h, allOdd h→distance g H≤distance g h
def preferred (g H:Graph)(i:Axis):=nearest g H ∧
  ∀h,allOdd h→distance g h=distance g H→colCost g H i≤colCost g h i

theorem choose (g H:Graph)(i:Axis)(near:nearest g H):
    ∃K,preferred g K i ∧ distance g K=distance g H:=by
  let P:=fun h=>allOdd h ∧ distance g h=distance g H
  have main(n:Nat)(h:∃K,P K ∧ colCost g K i≤n):∃ K,P K ∧ ∀q,P q→colCost g K i≤colCost g q i:=by
    induction n with
    | zero=>
      obtain ⟨j,u,v⟩:=h
      exact ⟨j,u,by intro q _; omega⟩
    | succ n ih=>
      by_cases z:∃K,P K ∧ colCost g K i≤n
      · exact ih z
      obtain ⟨j,u,v⟩:=h
      refine ⟨j,u,fun q p=>?_⟩
      have a:¬colCost g q i≤n:=fun w=>z ⟨q,p,w⟩
      omega
  obtain ⟨K,⟨o,s⟩,m⟩:=main (colCost g H i) ⟨H,⟨near.1,rfl⟩,Nat.le_refl _⟩
  exact ⟨K,⟨⟨o,by rw [s];exact near.2⟩,fun q a b=>m q ⟨a,b.trans s⟩⟩,s⟩

theorem endpoint (g H:Graph)(i:Axis)(h:preferred g H i)(x:Nat)(hx:x∈V):
    cost g H x≤4 ∧ (diff g H x i=true→total (plane i) (fun a=>D g H a x)≤2):=by
  have odd:allOdd (star H x):=oddSwitch H (dot x) h.1.1
  have c:=price g H x hx
  have l:=h.1.2 _ odd
  refine ⟨by omega,fun eq=>?_⟩
  have d:=col g H i x hx
  have e:D g H i x=1:=by simp [D,eq]
  have p:=separate (fun a=>D g H a x) i
  change _+_=cost g H x at p
  by_cases b:distance g (star H x)=distance g H
  · have q:=h.2 _ odd b
    omega
  omega
end Star81
end

-- phase81/Parity81.lean
section
namespace Parity81
open Core75 Fold75 Degree75 Shared78 Project80 PairBase78 Budget81 Defect80
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def value (g:Graph)(i:Axis):=crossing g i/4
def cost (g:Graph)(i j:Axis):=if i=j then 0 else total V (fun x=>m g i j x/2)/4

theorem exchange (g:Graph)(i j:Axis):m g i j=m g j i:=by
  funext x;unfold m;omega
theorem turn (g:Graph)(i j:Axis)(x:Nat):m g i j (step x i)=m g i j x:=by
  unfold m;rw [twice,commute x i j,same,same];omega

theorem pair (g:Graph)(i j:Axis)(h:i≠j):
    total V (defect g i j)+4*(col g i+col g j)=256+8*cost g i j:=by
  have e(x:Nat):defect g i j x+m g i j x=1+2*(m g i j x/2):=by
    unfold defect;rw [if_neg h]
    have a:∀u v w z:Bool,
       let k:=u.toNat+v.toNat+w.toNat+z.toNat
       (even (u,v,w,z)).toNat+k=1+2*(k/2):=by decide +kernel
    exact a _ _ _ _
  have q:=totalCong V _ _ (fun x _=>e x)
  rw [add,add,const,scale]at q
  let k:=fun x=>m g i j x/2
  obtain ⟨s,t⟩:=PairBase78.four k i j h (by intro x;simp [k,turn])
     (by intro x;unfold k;rw [exchange g i j,turn])
  have r:total V (m g i j)=4*(col g i+col g j):=by
    have a:=dc g i
    have b:=dc g j
    unfold m;rw [add,add,add,repeatSum (fun y=>(on g y i).toNat),repeatSum (fun y=>(on g y j).toNat)]
    unfold dir at a b;omega
  change total V (defect g i j)+total V (m g i j)=256+2*total V k at q
  unfold cost;rw [if_neg h];change _=256+8*(total V k/4)
  omega

theorem column (g:Graph)(i:Axis):crossing g i=4*value g i ∧
    value g i+6*col g i+edgeCount g=448+2*total axes (cost g i):=by
  have q:=totalCong (plane i) _ _ (fun j hj=>pair g i j (Ne.symm ((memCommon i i j).mp hj).1))
  simp only [add,scale,const,seven]at q
  change crossing g i + 4*(7*col g i+total (plane i) (col g))=_ at q
  have x:=separate (col g) i
  change _+_=edgeCount g at x
  have y:=separate (cost g i) i
  have d:cost g i i=0:=by simp [cost]
  unfold value
  omega

theorem mass (g:Graph):4*total axes (value g)=scaled g:=by
  have y(i:Axis):4*value g i=total V (incident g i):=by
    rw [←(column g i).1];unfold crossing slots
    have h:=separate (fun a=>total V (defect g i a)) i
    have eq:total V (defect g i i)=0:=by
      have z:∀x,defect g i i x=0:=by intro x;simp [defect]
      change total V (fun x=>defect g i i x)=0
      simp only [z,const,Nat.mul_zero]
    rw [eq,Nat.add_zero]at h
    rw [h,swapTotals];rfl
  rw [←scale]
  exact totalCong axes _ _ (fun i _=>y i)

theorem evenTotal (f:Axis→Axis→Nat)(d:∀i,f i i=0)(s:∀i j,f i j=f j i)
    (l:List Axis):∃u,total l (fun i=>total l (f i))=2*u:=by
  induction l with
  | nil=>exact ⟨0,rfl⟩
  | cons i l ih=>
    obtain ⟨u,t⟩:=ih
    refine ⟨u+total l (f i),?_⟩
    have a:total l (fun j=>f j i)=total l (f i):=totalCong _ _ _ (fun j _=>s j i)
    simp only [total,List.map_cons,List.sum_cons]
    change f i i+total l (f i)+total l (fun j=>f j i+total l (f j))=2*(u+total l (f i))
    rw [d,add,t,a];omega

theorem physical (g:Graph):
    ∃N,scaled g=8*N ∧ N%2=edgeCount g%2 ∧
    total axes (value g)=2*N ∧ (∀i,value g i%2=edgeCount g%2):=by
  have a:=mass g
  have q:=totalCong axes _ _ (fun i _=>(column g i).2)
  simp only [add,scale,const]at q
  change total axes (value g)+6*edgeCount g+8*edgeCount g=8*448+2*_ at q
  have d(i:Axis):cost g i i=0:=by simp [cost]
  have s(i j:Axis):cost g i j=cost g j i:=by
    unfold cost;rw [exchange g i j];by_cases t:i=j <;> simp [t,eq_comm]
  obtain ⟨u,p⟩:=evenTotal (cost g) d s axes
  rw [p] at q
  have odd: (total axes (value g)/2)%2=edgeCount g%2:=by omega
  refine ⟨total axes (value g)/2,by omega,odd,by omega,fun i=>?_⟩
  have x:=(column g i).2
  omega
end Parity81
end

-- phase81/Anchor81.lean
section
namespace Anchor81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81
open Charge79 (D)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
def touches (g H:Graph)(i a:Axis)(x:Nat):=
  if mark g H i x then D g H a x else 0
def commonSlot (g H:Graph)(i a:Axis)(x:Nat):=
  (diff g H x a && diff g H (step x i) a).toNat

theorem incidence (g H:Graph)(i:Axis)(p:Star81.preferred g H i):
    slots i (touches g H i)≤4*colCost g H i:=by
  have h(x:Nat)(hx:x∈V):total (plane i) (fun a=>touches g H i a x)≤2*D g H i x:=by
    unfold touches mark
    cases e:diff g H x i
    · simp [const]
    simpa only [D,e,↓reduceIte,Bool.toNat_true,Nat.mul_one]
      using (Star81.endpoint g H i p x hx).2 e
  have b:=totalLe V _ _ h
  rw [swapTotals,scale]at b
  change slots i (touches g H i)≤2*Slot79.edits g H i at b
  rw [Columns79.price]at b
  omega

theorem account (g H:Graph)(i a:Axis)(x:Nat):
    D g H a x+D g H a (step x i)≤commonSlot g H i a x+waste g H i a x+
    touches g H i a x+touches g H i a (step x a)+
    touches g H i a (step x i)+touches g H i a (step (step x i) a):=by
  have key:∀u v w z:Bool,
      w.toNat+z.toNat≤(w && z).toNat+(overlap (u^^v) w z).toNat+
        (if u then w.toNat else 0)+(if v then w.toNat else 0)+
        (if u then z.toNat else 0)+(if v then z.toNat else 0):=by decide +kernel
  have e:mark g H i (step (step x i) a)=mark g H i (step x a):=by rw [commute,equalBit]
  unfold touches waste commonSlot
  rw [e,equalBit]
  simp only [D,diff,same]
  exact key _ _ _ _

theorem shared (g H:Graph)(i:Axis)(p:Star81.preferred g H i):
    4*part (plane i) (diff g H)≤slots i (commonSlot g H i)+slots i (waste g H i)+16*colCost g H i:=by
  have a(j:Axis):4*colCost g H j≤total V (commonSlot g H i j)+total V (waste g H i j)+
      4*total V (touches g H i j):=by
    have x:=totalLe V _ _ (fun y _=>account g H i j y)
    simp only [add]at x
    rw [repeatSum (fun z=>touches g H i j (step z j)) i] at x
    simp only [repeatSum]at x
    have b:=Columns79.price g H j
    change total V (D g H j)=_ at b
    omega
  have u:=totalLe (plane i) _ _ (fun j _=>a j)
  rw [scale,add,add,scale]at u
  change 4*part (plane i) (diff g H)≤slots i (commonSlot g H i)+slots i (waste g H i)+
    4*slots i (touches g H i) at u
  have v:=incidence g H i p
  omega

theorem anchors (g H:Graph)(i:Axis)(p:Star81.preferred g H i)
    (small:colCost g H i≤1):
    2*distance g H≤slots i (commonSlot g H i)+2*Parity81.value g i+4*colCost g H i:=by
  have u:=shared g H i p
  have b:=Budget81.price g H i p.1.1
  have c:=parts g H i
  have a:Boundary80.p 0=0 ∧ Boundary80.p 1=7:=by decide +kernel
  have k:colCost g H i=0 ∨ colCost g H i=1:=by omega
  have d:=(Parity81.column g i).1
  rcases k with k|k <;>rw [k] at b <;>omega
end Anchor81
end

-- phase81/Copy81.lean
section
namespace Copy81
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81
open Charge79 (D)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def pack (E:Lab):Graph:=fun n=>E (n/8) ⟨n%8,by omega⟩
theorem unpack (E:Lab)(s:steady E):on (pack E)=E:=by
  funext x a
  have m:=a.isLt
  have t:addr x a/8=min x (step x a):=by unfold addr;omega
  have u:(⟨addr x a %8,by omega⟩:Axis)=a:=by apply Fin.ext;unfold addr;dsimp;omega
  change E (addr x a/8) ⟨addr x a%8,_⟩=_
  rw [t,u]
  by_cases p:x≤step x a
  · rw [Nat.min_eq_left p]
  rw [Nat.min_eq_right (by omega),s]

def layer (g H:Graph)(i:Axis):Lab:=fun x a=>if a=i then on g x a else on H x a
def lift (g H:Graph)(i:Axis)(s:Bool):Lab:=fun x a=>
  if x.testBit i.val=s then layer g H i x a else fold (layer g H i) i (step x i) a
def fixed (H:Graph)(i:Axis)(s:Bool):=∀x∈V,x.testBit i.val=s→∀a b:Axis,
   a≠b→a≠i→b≠i→even (shape (on H) a b x)=false
def copy (g H:Graph)(i:Axis)(s:Bool):=pack (lift g H i s)

theorem vertical (g H:Graph)(i:Axis)(s:Bool)(x:Nat):lift g H i s x i=on g x i:=by
  simp [lift,layer,fold,same]
theorem steadyLift (g H:Graph)(i:Axis)(s:Bool):steady (lift g H i s):=by
  have e:steady (layer g H i):=by intro x a;simp [layer,same]
  have f:=stay _ e i
  intro x a
  by_cases h:a=i
  · subst a;rw [vertical,vertical,same]
  unfold lift
  rw [Edge76.stay x a i h,commute x a i,e,f]

theorem horizontal (g H:Graph)(i:Axis)(s:Bool)(ok:fixed H i s)(x:Nat)(hx:x∈V)
    (a b:Axis)(ne:a≠b)(ai:a≠i)(bi:b≠i):
    even (shape (lift g H i s) a b x)=false:=by
  have r(t:Nat):shape (layer g H i) a b t=shape (on H) a b t:=by simp [shape,layer,ai,bi]
  by_cases side:x.testBit i.val=s
  · have h:shape (lift g H i s) a b x=shape (layer g H i) a b x:=by
      simp only [shape,lift,Edge76.stay x a i ai,Edge76.stay x b i bi,if_pos side]
    rw [h,r];exact ok x hx side a b ne ai bi
  have h:shape (lift g H i s) a b x=shape (fold (layer g H i) i) a b (step x i):=by
    simp only [shape,lift,Edge76.stay x a i ai,Edge76.stay x b i bi,if_neg side,commute x a i,commute x b i]
  rw [h,Bound75.parity _ _ _ _ ai bi,r]
  apply ok _ (Core75.small _ _ hx) _ a b ne ai bi
  rw [Edge76.bit]
  cases t:x.testBit i.val <;> cases s <;>simp_all

theorem across (g H:Graph)(i a:Axis)(s:Bool)(x:Nat)(ai:a≠i):
    even (shape (lift g H i s) i a x)=false:=by
  unfold shape;rw [vertical,vertical]
  have t:∀u v w:Bool,even (u,v,w,if u=v then !w else w)=false ∧
     even (u,v,(if u=v then !w else w),w)=false:=by decide +kernel
  have r:∀b c:Bool, (!b)=c ↔ b≠c:=by decide +kernel
  simp only [lift,Edge76.bit,r,twice,fold,layer,if_neg ai,↓reduceIte,same,commute x i a]
  by_cases side:x.testBit i.val=s
  · simp only [if_pos side,if_neg (show ¬x.testBit i.val≠s from fun f=>f side)]
    exact (t _ _ _).1
  simp only [if_neg side,if_pos side]
  exact (t _ _ _).2

theorem odd (g H:Graph)(i:Axis)(s:Bool)(ok:fixed H i s):allOdd (copy g H i s):=by
  intro x hx a b ne
  unfold copy;rw [unpack _ (steadyLift _ _ _ _)]
  by_cases h:a=i
  · subst a;exact across _ _ _ _ _ _ (Ne.symm ne)
  by_cases k:b=i
  · subst b
    have v:∀u v w z:Bool,even (u,v,w,z)=even (w,z,u,v):=by decide +kernel
    unfold shape;rw [v]; exact across g H i a s x h
  exact horizontal _ _ _ _ ok _ hx _ _ ne h k
end Copy81
end

-- phase81/Shore81.lean
section

namespace Shore81
open Core75 Fold75 Shared78 Degree75 Project80 Columns79 Budget81 Defect80 Copy81
open Charge79 (D)
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
def arc (g H:Graph)(i:Axis)(s:Bool)(a:Axis)(x:Nat):=
  if x.testBit i.val=s then D g H a x else 0
def edits (g H:Graph)(i:Axis)(s:Bool):=slots i (arc g H i s)/2

theorem halves (g H:Graph)(i:Axis)(s:Bool):slots i (arc g H i s)=2*edits g H i s:=by
  have q(a:Axis)(ha:a∈plane i):total V (arc g H i s a)=2*total V (PairBase78.half (arc g H i s a) a):=by
    apply PairBase78.double
    intro x
    simp only [arc,D,diff,same,Edge76.stay x a i ((memCommon i i a).mp ha).1]
  have e:=totalCong (plane i) _ _ q
  rw [scale]at e
  change slots i (arc g H i s)=2*_ at e
  unfold edits;omega

theorem freeColumn (g H:Graph)(i:Axis)(s:Bool):colCost g (copy g H i s) i=0:=by
  let r:=copy g H i s
  have eq:on r=lift g H i s:=unpack _ (steadyLift _ _ _ _)
  change colCost g r i=0
  have v:=Columns79.price g r i
  unfold Slot79.edits D diff at v
  simp only [eq,vertical,Bool.xor_self,Bool.toNat_false,const,Nat.mul_zero]at v
  omega

theorem cost (g H:Graph)(i:Axis)(s:Bool):
    distance g (copy g H i s)≤2*edits g H i s+Parity81.value g i:=by
  let r:=copy g H i s
  have eq:on r=lift g H i s:=unpack _ (steadyLift _ _ _ _)
  have keep:colCost g r i=0:=freeColumn g H i s
  have b(a:Axis)(ha:a∈plane i):4*colCost g r a≤
      4*total V (arc g H i s a)+total V (defect g i a):=by
    have ai:=((memCommon i i a).mp ha).1
    have t(x:Nat):D g r a x+D g r a (step x i)≤2*(arc g H i s a x+arc g H i s a (step x i))+defect g i a x:=by
      have test:∀u v w z k:Bool,
        (w^^k).toNat+(z^^(if u=v then !k else k)).toNat≤2*(w^^k).toNat+(even (u,v,w,z)).toNat ∧
        (w^^(if u=v then !k else k)).toNat+(z^^k).toNat≤2*(z^^k).toNat+(even (u,v,w,z)).toNat:=by decide +kernel
      have flip:∀u v:Bool, (!u)=v ↔ u≠v:=by decide +kernel
      simp only [arc,D,diff,eq,lift,layer,fold,Edge76.bit,flip,twice,commute x i a,same,
        defect,if_neg ai,if_neg (Ne.symm ai),↓reduceIte]
      by_cases h:x.testBit i.val=s
      · simp only [if_pos h,if_neg (show ¬x.testBit i.val≠s from fun w=>w h),Nat.add_zero]
        exact (test _ _ _ _ _).1
      simp only [if_neg h,if_pos h,Nat.zero_add]
      exact (test _ _ _ _ _).2
    have x:=totalLe V _ _ (fun y _=>t y)
    simp only [add,scale,repeatSum]at x
    have h:=Columns79.price g r a
    change total V (D g r a)=_ at h
    omega
  have t:=totalLe (plane i) _ _ b
  rw [scale,add,scale]at t
  change 4*part (plane i) (diff g r)≤4*slots i (arc g H i s)+crossing g i at t
  have a:=halves g H i s
  have d:=(Parity81.column g i).1
  have w:=parts g r i
  change distance g r≤_
  omega

theorem floor (g R H:Graph)(i:Axis)(s:Bool)(h:Star81.nearest g H)(a:fixed R i s):
    distance g H≤2*edits g R i s+Parity81.value g i:=
  Nat.le_trans (h.2 _ (odd g R i s a)) (cost g R i s)
theorem strict (g R H:Graph)(i:Axis)(s:Bool)(h:Star81.preferred g H i)
    (nonzero:0<colCost g H i)(a:fixed R i s):
    distance g H<2*edits g R i s+Parity81.value g i:=by
  have u:=odd g R i s a
  have v:=h.1.2 _ u
  have t:=cost g R i s
  by_cases e:distance g (copy g R i s)=distance g H
  · have z:=h.2 _ u e
    rw [freeColumn]at z
    omega
  omega

theorem split (g H:Graph)(i:Axis):
    edits g H i false+edits g H i true+colCost g H i=distance g H:=by
  have k(a:Axis):total V (arc g H i false a)+total V (arc g H i true a)=2*colCost g H a:=by
    rw [←Columns79.price,←add]
    apply totalCong
    intro x _
    unfold arc;cases x.testBit i.val <;>simp
  have q:=totalCong (plane i) _ _ (fun a _=>k a)
  rw [add,scale]at q
  change slots i (arc g H i false)+slots i (arc g H i true)=2*part (plane i) (diff g H)at q
  rw [halves,halves]at q
  have a:=parts g H i
  omega

theorem limit (g H:Graph)(i:Axis)(h:Star81.preferred g H i)(z:0<colCost g H i):
    colCost g H i+1≤Parity81.value g i ∧
    (distance g H%2=Parity81.value g i%2→colCost g H i+2≤Parity81.value g i):=by
  have f(s:Bool):fixed H i s:=fun x hx _ a b ne _ _=>h.1.1 x hx a b ne
  have a:=strict g H H i true h z (f true)
  have b:=strict g H H i false h z (f false)
  have t:=split g H i
  omega
end Shore81
end

-- phase81/Column81.lean
section
namespace Column81
open Core75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem zero (H:Graph)(o:allOdd H)(i:Axis):crossing H i=0:=by
  have h(a:Axis)(p:a∈plane i):total V (defect H i a)=0:=by
    have ne:=Ne.symm ((memCommon i i a).mp p).1
    have z(x:Nat)(hx:x∈V):defect H i a x=0:=by simp [defect,ne,o x hx i a ne]
    rw [totalCong V _ _ z,const,Nat.mul_zero]
  unfold crossing slots
  rw [totalCong _ _ _ h,const,Nat.mul_zero]

theorem sameParity (g H:Graph)(ho:allOdd H)(i:Axis):
    distance g H%2=value g i%2:=by
  have k(l:List Axis):(total l (colCost g H)+total l (PairBase78.col g))%2=
      total l (PairBase78.col H)%2:=by
    induction l with
    | nil=>rfl
    | cons a l ih=>
      have t:=Columns79.parity g H a
      change (colCost g H a+total l (colCost g H)+(PairBase78.col g a+total l (PairBase78.col g)))%2=
        (PairBase78.col H a+total l (PairBase78.col H))%2
      omega
  have y:=k axes
  change (part axes (diff g H)+edgeCount g)%2=edgeCount H%2 at y
  rw [distEq]at y
  have x:=column g i
  have z:=column H i
  have n:=zero H ho i
  omega

theorem bound (g H:Graph)(i:Axis)(p:Star81.preferred g H i):
    colCost g H i≤value g i-2:=by
  by_cases h:colCost g H i=0
  · omega
  have z:=(Shore81.limit g H i p (by omega)).2 (sameParity g H p.1.1 i)
  omega

theorem optimal (g H:Graph)(i:Axis)(near:Star81.nearest g H):
    ∃K,Star81.nearest g K ∧ distance g K=distance g H ∧
        colCost g K i≤value g i-2 ∧
        (∀x∈V,diff g K x i=true→Star81.cost g K x≤3):=by
  obtain ⟨K,p,d⟩:=Star81.choose _ _ i near
  refine ⟨K,p.1,d,bound g K i p,?_⟩
  intro x hx e
  have z:=(Star81.endpoint _ _ _ p x hx).2 e
  have w:=separate (fun a=>Charge79.D g K a x) i
  change _+_=Star81.cost g K x at w
  have v:Charge79.D g K i x=1:=by simp [Charge79.D,e]
  omega
end Column81
end

-- phase81/Threshold81.lean
section
namespace Threshold81
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81
set_option maxHeartbeats 1300000
set_option maxRecDepth 4900
def least (g:Graph)(i:Axis):=∀j:Axis,value g i≤value g j

theorem argmin (g:Graph):∃i,least g i:=by
  have f(n:Nat)(x:∃i,value g i≤n):∃i,least g i:=by
    induction n with
    | zero=>obtain ⟨i,h⟩:=x;exact ⟨i,fun _=>by omega⟩
    | succ m ih=>
      by_cases a:∃i,value g i≤m
      · exact ih a
      obtain ⟨i,h⟩:=x
      refine ⟨i,fun j=>?_⟩
      have e:¬value g j≤m:=fun k=>a ⟨j,k⟩
      omega
  exact f (value g 0) ⟨0,Nat.le_refl _⟩

theorem list (g:Graph)(he:edgeCount g=683)(df:scaled g=8*53)(i:Axis)(h:least g i):
    let v:=value g i
    v=1 ∨ v=3 ∨ v=5 ∨ v=7 ∨ v=9 ∨ v=11 ∨ v=13:=by
  obtain ⟨n,a,_,c,b⟩:=physical g
  have t:=totalLe axes _ _ (fun j _=>h j)
  rw [const]at t
  change 8*value g i≤total axes (value g)at t
  have w:=b i
  omega

structure Board (g H:Graph)(i:Axis)(v z:Nat):Prop where
  leastCount: least g i
  count: value g i=v
  best: Star81.preferred g H i
  exactCost: distance g H=15
  vertical: colCost g H i=z
  bounded: z≤4 ∧ z≤v-2
  shore: ∀s R, Copy81.fixed R i s→15≤2*Shore81.edits g R i s+v
  gap: ∀s R, 0<z→Copy81.fixed R i s→15<2*Shore81.edits g R i s+v
  point: ∀x∈V, Star81.cost g H x≤4 ∧
    (diff g H x i=true→total (plane i) (fun a=>Charge79.D g H a x)≤2)
  budget: 4*(Boundary80.p z+z)+2*slots i (waste g H i)≤4*v+60
  overlap: z≤1→30≤slots i (Anchor81.commonSlot g H i)+2*v+4*z

theorem reduce (g:Graph)(i:Axis)(h:least g i)(v:value g i≤13)
    (u:∃H,Star81.nearest g H ∧ distance g H=15):
    ∃ H z, Board g H i (value g i) z:=by
  obtain ⟨R,o,q⟩:=u
  obtain ⟨H,p,hc⟩:=Star81.choose g R i o
  have e:distance g H=15:=hc.trans q
  have x:crossing g i=4*value g i:=(column g i).1
  have s:=short g H i p.1.1 (by omega) (by omega)
  refine ⟨H,colCost g H i,h,rfl,p,e,rfl,⟨s,Column81.bound g H i p⟩,?_,?_,Star81.endpoint g H i p,?_,?_⟩
  · intro b J f;simpa only [e] using Shore81.floor _ _ _ i b p.1 f
  · intro b J z f;simpa only [e] using Shore81.strict _ _ _ i b p z f
  · have t:=Budget81.price g H i p.1.1;omega
  intro z
  have t:=Anchor81.anchors g H i p z
  omega

-- Input rows are in physical coordinates, including inverse isometric images.
def covers (g:Graph)(v:Nat)(family:Graph→Prop):=
  ∀ i H z,Board g H i v z→∃ W,family W ∧ edgeCount W=15 ∧ Ledger80.represents g W

theorem close (g:Graph)(ok:free g)(he:edgeCount g=683)(df:scaled g=8*53)
    (near:∃H,Star81.nearest g H ∧ distance g H=15)
    (v:Nat)(small:v≤13)(family:Graph→Prop)
    (geometry:covers g v family)(eliminate:∀W,family W→Ledger80.rejected W)
    (i:Axis)(mn:least g i):value g i≠v:=by
  intro val
  obtain ⟨H,z,b⟩:=reduce _ _ mn (by omega) near
  have lo:Empty79.low g:=by rw [Empty79.low,←b.exactCost];exact b.best.1.2
  rw [val]at b
  obtain ⟨W,p,n,s⟩:=geometry _ _ _ b
  exact Ledger80.exclusion g W ok he df lo n (eliminate W p) s

def historical (g:Graph):=∀i,least g i→value g i≠1 ∧ value g i≠3 ∧ value g i≠11 ∧ value g i≠13
def checked (g:Graph)(v:Nat):=∃family,covers g v family ∧ ∀W,family W→Ledger80.rejected W

theorem fiftyFive (g:Graph)(ok:free g)(he:edgeCount g=683)
    (floor:8*53≤scaled g)
    (radius:scaled g=8*53→∃H,Star81.nearest g H ∧ distance g H=15)
    (old:scaled g=8*53→historical g)
    (five:scaled g=8*53→checked g 5)(seven:scaled g=8*53→checked g 7)
    (nine:scaled g=8*53→checked g 9) : 8*55≤scaled g:=by
  obtain ⟨n,t,b,_,_⟩:=physical g
  by_cases df:scaled g=8*53
  · obtain ⟨i,m⟩:=argmin g
    have l:=list _ he df _ m
    have a:=old df i m
    have r(v:Nat)(s:v≤13)(u:checked g v):value g i≠v:=by
      obtain ⟨f,c,j⟩:=u
      exact close g ok he df (radius df) v s f c j i m
    have e:=r 5 (by decide) (five df)
    have k:=r 7 (by decide) (seven df)
    have y:=r 9 (by decide) (nine df)
    omega
  omega

end Threshold81
end

-- phase82/Panel82.lean
section
namespace Panel82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81
open Pivot79 (switch onSwitch oddSwitch)
open Charge79 (D)
set_option maxHeartbeats 1000000
set_option maxRecDepth 5200

def side (i:Axis)(s:Bool)(u:Nat→Bool):=fun x=>u x && (x.testBit i.val==s)
def flip (H:Graph)(i:Axis)(s:Bool)(u:Nat→Bool):= switch H (side i s u)
def admitted (g H:Graph)(i:Axis)(u:Nat→Bool):=
   (∀x∈V,u (step x i)=u x) ∧ (∀x∈V,u x=true→diff g H x i=true)

theorem vertical (g H:Graph)(i:Axis)(s:Bool)(u:Nat→Bool)(p:admitted g H i u):
    2*colCost g (flip H i s u) i+volume u=2*colCost g H i:=by
  have b(x:Nat)(v:x∈V):D g (flip H i s u) i x+(u x).toNat=D g H i x:=by
    have t:=p.2 x v
    have key:∀g h u t s:Bool,(u=true→(g^^h)=true) →
        (g^^(h^^((u && (t==s))^^(u && ((!t)==s))))).toNat+u.toNat=(g^^h).toNat:=by decide +kernel
    simp only [D,diff,flip,onSwitch,slope,side,Edge76.bit,p.1 x v]
    exact key _ _ _ _ _ t
  have z:=totalCong V _ _ b
  rw [add]at z
  change Slot79.edits g (flip H i s u) i +volume u=Slot79.edits g H i at z
  rw [Columns79.price,Columns79.price]at z
  exact z

theorem pay (g H:Graph)(i:Axis)(s:Bool)(u:Nat→Bool)(p:admitted g H i u)
    (h:Star81.preferred g H i)(live:0<volume u):
    2*part (plane i) (diff g H)+volume u+4 ≤ 2*part (plane i) (diff g (flip H i s u)):=by
  let K:=flip H i s u
  have v:2*colCost g K i+volume u=2*colCost g H i:=vertical _ _ _ _ _ p
  have o:allOdd K:=oddSwitch H _ h.1.1
  have f:=h.1.2 K o
  have a:=parts g H i
  have b:=parts g K i
  have c:=Column81.sameParity g H h.1.1 i
  have d:=Column81.sameParity g K o i
  change _≤2*part (plane i) (diff g K)
  by_cases tie:distance g K=distance g H
  · have cap:=h.2 K o tie
    omega
  omega

theorem move (g H:Graph)(i a:Axis)(s:Bool)(u:Nat→Bool)(x:Nat)(ne:a≠i):
    diff g (flip H i s u) x a =
      (diff g H x a ^^ (slope u x a && (x.testBit i.val==s))):=by
  simp only [diff,flip,onSwitch,slope,side,Edge76.stay x a i ne]
  have key:∀p q r s t:Bool,
      (p^^(q^^((r&&t)^^(s&&t))))=((p^^q)^^((r^^s)&&t)):=by decide +kernel
  exact key _ _ _ _ _
end Panel82
end

-- phase82/Load82.lean
section
namespace Load82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81 Panel82
open Charge79 (D)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def paySlot (g H:Graph)(i:Axis)(u:Nat→Bool)(b:Bool)(a:Axis)(x:Nat):=
  (slope u x a && (diff g H x a==b) && (diff g H (step x i) a==b)).toNat
def load (g H:Graph)(i:Axis)(u:Nat→Bool)(b:Bool):=slots i (paySlot g H i u b)

theorem lane (g H:Graph)(i a:Axis)(ne:a≠i)(u:Nat→Bool)(p:admitted g H i u)
    (x:Nat)(v:x∈V):
    let K:=fun b=>flip H i b u
    D g (K true) a x+D g (K false) a x+
      D g (K true) a (step x i)+D g (K false) a (step x i)+2*paySlot g H i u true a x =
      2*(D g H a x+D g H a (step x i)+paySlot g H i u false a x):=by
  have test:∀p q s t:Bool,
      (p^^(s&&(t==true))).toNat+(p^^(s&&(t==false))).toNat+
      (q^^(s&&((!t)==true))).toNat+(q^^(s&&((!t)==false))).toNat+
      2*(s && (p==true) && (q==true)).toNat=
      2*(p.toNat+q.toNat+(s && (p==false) && (q==false)).toNat):=by decide +kernel
  have sw:slope u (step x i) a=slope u x a:=by
    unfold slope;rw [commute x i a,p.1 _ v,p.1 _ (small x a v)]
  simp only [D,Panel82.move _ _ _ _ _ _ _ ne,sw,Edge76.bit,paySlot]
  exact test _ _ _ _

theorem delta (g H:Graph)(i:Axis)(u:Nat→Bool)(p:admitted g H i u):
    2*part (plane i) (diff g (flip H i true u))+
    2*part (plane i) (diff g (flip H i false u))+load g H i u true=
    4*part (plane i) (diff g H)+load g H i u false:=by
  have m(a:Axis)(ha:a∈plane i):
      2*colCost g (flip H i true u) a+2*colCost g (flip H i false u) a+
        total V (paySlot g H i u true a)=4*colCost g H a+total V (paySlot g H i u false a):=by
    have r:=totalCong V _ _ (lane g H i a ((memCommon i i a).mp ha).1 u p)
    simp only [add,scale,repeatSum] at r
    have h(L:Graph):total V (D g L a)=2*colCost g L a:=Columns79.price _ _ _
    simp only [h]at r
    omega
  have t:=totalCong (plane i) _ _ m
  simp only [add,scale]at t
  exact t

theorem subset (g H:Graph)(i:Axis)(u:Nat→Bool)(p:admitted g H i u)
    (min:Star81.preferred g H i)(live:0<volume u):
    2*volume u+8+load g H i u true≤load g H i u false:=by
  have a:=pay g H i true _ p min live
  have b:=pay g H i false _ p min live
  have c:=delta g H i _ p
  omega
end Load82
end

-- phase82/Group82.lean
section
namespace Group82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81 Panel82 Load82
set_option maxHeartbeats 1000000
set_option maxRecDepth 5200

abbrev Sites:=Nat→Bool
def separated (i:Axis)(u v:Sites):=
   ∀x∈V,u x=true → v x=false ∧ ∀a:Axis,a≠i→v (step x a)=false
def join (u v:Sites):Sites:=fun x=>u x || v x
-- Each part on the two shores represents the same nonempty set of sites.
inductive Parts (g H:Graph)(i:Axis):Sites→Nat→Prop
  | one (u:Sites) : admitted g H i u→0<volume u→Parts g H i u 1
  | more {u v:Sites}{k l:Nat} : Parts g H i u k→Parts g H i v l→
       separated i u v→Parts g H i (join u v) (k+l)

theorem volumes (i:Axis)(u v:Sites)(h:separated i u v):
    volume (join u v)=volume u+volume v:=by
  unfold volume;rw [←add];apply totalCong
  intro x hx
  cases q:u x
  · simp [join,q]
  simp [join,q,(h x hx q).1]

theorem charges (g H:Graph)(i:Axis)(u v:Sites)(h:separated i u v)(b:Bool):
    load g H i (join u v) b=load g H i u b+load g H i v b:=by
  unfold load slots
  rw [←add];apply totalCong;intro a ha
  rw [←add];apply totalCong;intro x hx
  have ne:=((memCommon i i a).mp ha).1
  have q:u x=true→v x=false ∧ v (step x a)=false:=by
    intro p;obtain ⟨y,z⟩:=h _ hx p;exact ⟨y,z _ ne⟩
  have r:u (step x a)=true→v x=false ∧ v (step x a)=false:=by
    intro p;obtain ⟨y,z⟩:=h _ (small x a hx) p
    have z:=z _ ne;rw [twice]at z;exact ⟨z,y⟩
  have test:∀p q r s a b:Bool,(p=true→r=false ∧ s=false)→(q=true→r=false ∧ s=false)→
     (((p||r)^^(q||s))&&a&&b).toNat=((p^^q)&&a&&b).toNat+((r^^s)&&a&&b).toNat:=by decide +kernel
  exact test _ _ _ _ _ _ q r

theorem many (g H:Graph)(i:Axis)(u:Sites)(k:Nat)(min:Star81.preferred g H i)
    (p:Parts g H i u k):
    2*volume u+8*k+load g H i u true≤load g H i u false:=by
  induction p with
  | one u a b=>exact subset g H i u a min b
  | more a b e h j=>rw [volumes _ _ _ e,charges _ _ _ _ _ e,charges _ _ _ _ _ e];omega
end Group82
end

-- phase82/Component82.lean
section
namespace Component82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81 Panel82 Load82 Group82
set_option maxHeartbeats 1200000
set_option maxRecDepth 5700

def exterior (g H:Graph)(i a:Axis)(x:Nat):=
  ((!slope (mark g H i) x a) && (diff g H x a ^^ diff g H (step x i) a)).toNat

theorem whereDefects (g H:Graph)(i:Axis)(ho:allOdd H):
    load g H i (mark g H i) false+load g H i (mark g H i) true+slots i (exterior g H i)=
    4*Parity81.value g i:=by
  rw [←(Parity81.column g i).1]
  unfold load crossing slots
  rw [←add,←add]
  apply totalCong;intro a ha
  rw [←add,←add]
  apply totalCong;intro x hx
  have t:=Budget81.localEq g H i a ha x hx ho
  have k:∀p q b:Bool,
      (b && (p==false) && (q==false)).toNat + (b && (p==true) && (q==true)).toNat+
        ((!b)&&(p^^q)).toNat+p.toNat+q.toNat=b.toNat+2*(overlap b p q).toNat:=by decide +kernel
  have w:=k (diff g H x a) (diff g H (step x i) a) (slope (mark g H i) x a)
  unfold exterior paySlot Charge79.D waste at *
  omega

theorem components (g H:Graph)(i:Axis)(p:Star81.preferred g H i)(k:Nat)
    (partition:Parts g H i (mark g H i) k):
    4*(colCost g H i+2*k)+2*load g H i (mark g H i) true+slots i (exterior g H i)
       ≤4*Parity81.value g i:=by
  have h:=many g H i _ k p partition
  have d:=whereDefects g H i p.1.1
  have t:volume (mark g H i)=2*colCost g H i:=price g H i
  omega

theorem nonempty (g H:Graph)(i:Axis)(h:0<colCost g H i):Parts g H i (mark g H i) 1:=by
  have t:volume (mark g H i)=2*colCost g H i:=Columns79.price g H i
  exact Parts.one _ ⟨fun x _=>equalBit _ _ _ x,fun _ _ e=>e⟩ (by omega)

theorem lower {α:Type}(l:List α)(f:α→Nat)(x:α)(h:x∈l):f x≤total l f:=by
  induction l with
  | nil=>simp at h
  | cons a l ih=>
    change f x≤f a+total l f
    rcases List.mem_cons.mp h with r|r
    · subst x;omega
    have z:=ih r;omega
theorem slot (i a:Axis)(x:Nat)(h:a≠i)(v:x∈V)(f:Axis→Nat→Nat):f a x≤slots i f:=
  Nat.le_trans (lower V (f a) x v) (lower (plane i) (fun b=>total V (f b)) a ((memCommon i i a).mpr ⟨h,h⟩))

def clean (g H:Graph)(i:Axis):=
  ∀a:Axis,a≠i→∀x∈V,
   if slope (mark g H i) x a then diff g H x a=false ∨ diff g H (step x i) a=false
   else diff g H x a=diff g H (step x i) a

theorem equality (g H:Graph)(i:Axis)(p:Star81.preferred g H i)
    (e:Parity81.value g i=colCost g H i+2)(pos:0<colCost g H i):
    clean g H i ∧ (∀k,Parts g H i (mark g H i) k→k≤1) ∧
    (∀s:Bool,2*Shore81.edits g H i s+colCost g H i=distance g H ∧
       ∀R,Copy81.fixed R i s→Shore81.edits g H i s≤Shore81.edits g R i s):=by
  have w:=components g H i p 1 (nonempty _ _ _ pos)
  refine ⟨?_,fun k v=>by have t:=components _ _ _ p k v;omega,?_⟩
  · intro a h x v
    have u:=slot i a x h v (exterior g H i)
    have t:=slot i a x h v (paySlot g H i (mark g H i) true)
    change _≤load g H i (mark g H i) true at t
    have a1:paySlot g H i (mark g H i) true a x=0:=by omega
    have a2:exterior g H i a x=0:=by omega
    have tab:∀s p q:Bool,(s && (p==true) && (q==true)).toNat=0→
        ((!s) && (p^^q)).toNat=0→(if s then p=false ∨ q=false else p=q):=by decide +kernel
    exact tab _ _ _ a1 a2
  have a(s:Bool):Copy81.fixed H i s:=fun x v _ b c ne _ _=>p.1.1 x v b c ne
  have m:=Shore81.strict g H H i true p pos (a true)
  have n:=Shore81.strict g H H i false p pos (a false)
  have d:=Column81.sameParity g H p.1.1 i
  have j:=Shore81.split g H i
  intro s
  have t:2*Shore81.edits g H i s+colCost g H i=distance g H:=by cases s <;>omega
  exact ⟨t,fun R z=>by have c:=Shore81.strict g R H i s p pos z;omega⟩
end Component82
end

-- phase82/Rows82.lean
section
namespace Rows82
open Core75 Fold75 Degree75 Shared78 Project80 Columns79 Projected81 Budget81 Panel82
set_option maxHeartbeats 900000
theorem flat (g H:Graph)(i:Axis)(o:allOdd H)(e:colCost g H i=0):
    slots i (Anchor81.commonSlot g H i)+2*Parity81.value g i=2*distance g H:=by
  have off(x:Nat)(hx:x∈V):mark g H i x=false:=by
    have w:=Component82.lower V (Charge79.D g H i) x hx
    have u:=Columns79.price g H i
    change total V (Charge79.D g H i)=_ at u
    have z:Charge79.D g H i x=0:=by omega
    change (mark g H i x).toNat=0 at z
    cases t:mark g H i x <;>simp_all
  have h(a:Axis)(ha:a∈plane i):
      total V (Defect80.defect g i a)+2*total V (Anchor81.commonSlot g H i a)=4*colCost g H a:=by
    have t(x:Nat)(hx:x∈V):
        Defect80.defect g i a x+2*Anchor81.commonSlot g H i a x=
        Charge79.D g H a x+Charge79.D g H a (step x i):=by
      have eq:=localEq g H i a ha x hx o
      simp only [waste,slope,off x hx,off _ (small x a hx)] at eq
      unfold Charge79.D Anchor81.commonSlot at *
      cases b:diff g H x a <;> cases c:diff g H (step x i) a <;>
        simp [b,c,overlap]at eq ⊢ <;>omega
    have w:=totalCong V _ _ t
    rw [add,scale,add,repeatSum]at w
    have u:=Columns79.price g H a
    change total V (Charge79.D g H a)=_ at u
    omega
  have t:=totalCong (plane i) _ _ h
  rw [add,scale,scale]at t
  change crossing g i+2*slots i (Anchor81.commonSlot g H i)=4*part (plane i) (diff g H) at t
  have w:=parts g H i
  have x:= (Parity81.column g i).1
  omega
end Rows82
end

-- phase85/Cases85.lean
section
namespace Cases85
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
set_option maxHeartbeats 950000

structure Case (g H:Graph)(i:Axis)(t v:Nat):Prop where
  good:free g
  size:edgeCount g=683
  defect:scaled g=456
  leastV:least g i
  count:value g i=v
  near:Star81.preferred g H i
  cost:distance g H=t
  vertical:colCost g H i≤v-2
  flat:colCost g H i=0 → slots i (Anchor81.commonSlot g H i)+2*v=2*t

def closed (g:Graph)(t v:Nat):Prop:=∀i H,¬Case g H i t v

theorem reduce (g K:Graph)(i:Axis)(o:free g)(e:edgeCount g=683)(d:scaled g=456)
     (m:least g i)(n:Star81.nearest g K):
    ∃H,Case g H i (distance g K) (value g i):=by
  obtain ⟨H,q,t⟩:=Star81.choose g K i n
  exact ⟨H,o,e,d,m,rfl,q,t,Column81.bound _ _ _ q,
    fun u=>by rw [←t];exact Rows82.flat _ _ _ q.1.1 u⟩

structure Inputs (g:Graph):Prop where
  radius:∃K,Star81.nearest g K ∧ (distance g K=15 ∨ distance g K=17)
  one:closed g 15 1
  three:closed g 15 3
  single:closed g 17 1
  triple:closed g 17 3
  upper:closed g 17 11
  top:closed g 17 13

theorem remaining (g:Graph)(o:free g)(e:edgeCount g=683)(d:scaled g=456)(p:Inputs g):
    (∀i,5≤value g i) ∧ ∃i H, (Case g H i 15 (value g i) ∧ value g i≤13) ∨
      (Case g H i 17 (value g i) ∧ (value g i=5 ∨ value g i=7 ∨ value g i=9)):=by
  obtain ⟨K,k,t⟩:=p.radius
  obtain ⟨i,m⟩:=argmin g
  obtain ⟨H,b⟩:=reduce g K i o e d m k
  obtain ⟨n,a,_,c,j⟩:=physical g
  have u:=totalLe axes _ _ (fun l _=>m l)
  rw [const]at u
  change 8*value g i≤total axes (value g)at u
  have w:=j i
  have h:value g i≤13:=by omega
  have y:value g i%2=1:=by omega
  have deny (r l:Nat)(eq:distance g K=r)(cl:closed g r l):value g i≠l:=by
    intro q
    rw [eq,q] at b
    exact cl i H b
  rcases t with t|t
  · have l:=deny _ _ t p.one
    have r:=deny _ _ t p.three
    rw [t]at b
    exact ⟨fun l=>Nat.le_trans (by omega) (m l),i,H,Or.inl ⟨b,h⟩⟩
  · have l:=deny _ _ t p.single
    have r:=deny _ _ t p.triple
    have g1:=deny _ _ t p.upper
    have g2:=deny _ _ t p.top
    rw [t]at b
    exact ⟨fun l=>Nat.le_trans (by omega) (m l),i,H,Or.inr ⟨b,by omega⟩⟩
theorem fiveSeven (g:Graph)(o:free g)(e:edgeCount g=683)(d:scaled g=456)
   (p:Inputs g)(nine:closed g 17 9):
    (∀i,5≤value g i) ∧ ∃i H, (Case g H i 15 (value g i) ∧ value g i≤13) ∨
      (Case g H i 17 (value g i) ∧ (value g i=5 ∨ value g i=7)):=by
  obtain ⟨m,i,H,k⟩:=remaining g o e d p
  refine ⟨m,i,H,?_⟩
  rcases k with k|⟨x,y|y|y⟩
  · exact .inl k
  · exact .inr ⟨x,.inl y⟩
  · exact .inr ⟨x,.inr y⟩
  · rw [y] at x; exact False.elim (nine i H x)
end Cases85
end

-- phase85/Exchange85.lean
section
namespace Exchange85
open Core75 Fold75 Degree75 Shared78 Ledger80
set_option maxHeartbeats 850000
set_option maxRecDepth 4800

def eqPattern (P Q:Graph):=∀x∈V,∀a b:Axis,a≠b→
    even (shape (on P) a b x)=even (shape (on Q) a b x)
def apart (P R:Graph):=∀x∈V,∀a:Axis,on P x a=true→on R x a=false
def joint (P R:Graph)(n:Nat):=P n && R n
def marked (P:Graph)(a:Axis)(x:Nat):=(on P x a).toNat

theorem weight (P:Graph):Charge79.sum (marked P)=2*edgeCount P:=by
  have t:=Charge79.totalD P (xorWord P P)
  rw [Ledger80.cost]at t
  have s:Charge79.D P (xorWord P P)=marked P:=by funext a x;unfold Charge79.D;rw [Ledger80.edits];rfl
  rw [s]at t;exact t

theorem counts (P R:Graph):
    edgeCount (xorWord P R)+2*edgeCount (joint P R)=edgeCount P+edgeCount R:=by
  have test:∀u v:Bool,(u^^v).toNat+2*(u&&v).toNat=u.toNat+v.toNat:=by decide +kernel
  have q:Charge79.sum (fun a x=>marked (xorWord P R) a x+2*marked (joint P R) a x)=
         Charge79.sum (fun a x=>marked P a x+marked R a x):=by
    apply totalCong;intro a _;apply totalCong;intro x _
    exact test _ _
  simp only [Charge79.plus,Charge79.times,weight]at q
  omega

theorem noJoint (P R:Graph):edgeCount (joint P R)=0 ↔ apart P R:=by
  have h:=weight (joint P R)
  constructor
  · intro s x u a yes
    have q:=Component82.lower V (marked (joint P R) a) x u
    have w:=Component82.lower axes (fun j=>total V (marked (joint P R) j)) a (Sites75.member a)
    change total V (marked (joint P R) a)≤Charge79.sum (marked (joint P R)) at w
    have y:marked (joint P R) a x=0:=by omega
    change (on P x a && on R x a).toNat=0 at y
    cases p:on R x a <;>simp_all
  intro e
  have z:Charge79.sum (marked (joint P R))=0:=by
    have q(a:Axis)(_ : a∈axes):total V (marked (joint P R) a)=0:=by
      have w(x:Nat)(u:x∈V):marked (joint P R) a x=0:=by
        change (on P x a && on R x a).toNat=0
        cases p:on P x a
        · rfl
        simp [e _ u a p]
      rw [totalCong _ _ _ w,const,Nat.mul_zero]
    unfold Charge79.sum;rw [totalCong _ _ _ q,const,Nat.mul_zero]
  omega

theorem combine (P R:Graph)(x:Nat)(a b:Axis):
    even (shape (on (xorWord P R)) a b x)=
        !(even (shape (on P) a b x) ^^ even (shape (on R) a b x)):=by
  have h:∀p q r s t u v w:Bool,
    even (p^^t,q^^u,r^^v,s^^w)= !(even (p,q,r,s) ^^ even (t,u,v,w)):=by decide +kernel
  exact h _ _ _ _ _ _ _ _

theorem replace (g P Q R:Graph)(ho:nearest g (xorWord g (xorWord P R)))
    (sep:apart P R)(same:eqPattern P Q)(cheap:edgeCount Q≤edgeCount P):
    edgeCount Q=edgeCount P ∧ apart Q R ∧ nearest g (xorWord g (xorWord Q R)):=by
  have odd:allOdd (xorWord g (xorWord Q R)):=by
    apply (Ledger80.parity g _).mpr
    have t:represents g (xorWord P R):=(Ledger80.parity g _).mp ho.1
    intro x u a b ne
    rw [t _ u _ _ ne,combine,combine,same _ u _ _ ne]
  have q:=ho.2 _ odd
  have c:=counts Q R
  have d:=counts P R
  have j:edgeCount (joint P R)=0:=(noJoint _ _).mpr sep
  rw [Ledger80.cost,Ledger80.cost]at q
  refine ⟨by omega,(noJoint _ _).mp (by omega),odd,?_⟩
  intro J e
  have t:=ho.2 J e
  rw [Ledger80.cost] at t ⊢
  omega
def neighbor (W:Graph)(x:Nat)(a:Axis):=∃b:Axis,a≠b ∧
   (on W x b=true ∨ on W (step x a) b=true ∨ on W (step x b) a=true)
def notAlone (g:Graph):=∀W,nearest g (xorWord g W)→
   ∀x∈V,∀a:Axis,on W x a=true→Defect80.incident g a x=7→neighbor W x a

theorem intersection (g P R:Graph)(ho:nearest g (xorWord g (xorWord P R)))
    (sep:apart P R)(na:notAlone g)(x:Nat)(hx:x∈V)(a:Axis)
    (onR:on R x a=true)(zero:Defect80.incident g a x=7)(iso:¬neighbor R x a):
    ∀Q,eqPattern P Q→edgeCount Q≤edgeCount P→on Q x a=false ∧ neighbor Q x a:=by
  intro Q same size
  obtain ⟨_,d,h⟩:=replace _ _ _ _ ho sep same size
  have no:on Q x a=false:=by
    have t:=d _ hx a
    cases e:on Q x a <;>simp_all
  refine ⟨no,?_⟩
  have r:on (xorWord Q R) x a=true:=by change (on Q x a ^^ on R x a)=true;simp [no,onR]
  obtain ⟨b,w,j⟩:=na _ h x hx a r zero
  have lift(y:Nat)(i:Axis)(hy:on (xorWord Q R) y i=true)
      (m:on R y i=true→neighbor R x a):on Q y i=true:=by
    have p:on R y i=false:=by cases t:on R y i <;>simp_all
    change (on Q y i ^^ on R y i)=true at hy
    simpa [p] using hy
  refine ⟨b,w,?_⟩
  rcases j with t|t|t
  · exact Or.inl (lift _ _ t (fun u=>⟨b,w,Or.inl u⟩))
  · exact Or.inr (Or.inl (lift _ _ t (fun u=>⟨b,w,Or.inr (Or.inl u)⟩)))
  exact Or.inr (Or.inr (lift _ _ t (fun u=>⟨b,w,Or.inr (Or.inr u)⟩)))
end Exchange85
end

-- phase85/Subset85.lean
section
namespace Subset85
open Core75 Fold75 Shared78 Degree75 Defect80 Exchange85
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
abbrev Price:=Axis→Axis→Nat→Nat
def totalP (f:Price):=total axes fun a=>total axes fun b=>total V (f a b)
def four (f:Price)(a b:Axis)(x:Nat):=
  f a b x+f a b (step x b)+f b a x+f b a (step x a)
theorem times (f:Price):totalP (four f)=4*totalP f:=by
  let z:=fun a b=>total V (f a b)
  have q(a b:Axis):total V (four f a b)=2*z a b+2*z b a:=by
    unfold four
    rw [add,add,add,repeatSum,repeatSum];unfold z;omega
  have e:=swapTotals axes axes z
  unfold totalP
  simp only [q,add,scale]
  rw [← e];change 2*totalP f+2*totalP f=4*totalP f;omega
theorem bridge (f:Price):totalP f=Charge79.sum (fun a x=>total axes fun b=>f a b x):=by
  apply totalCong;intro a _;exact swapTotals _ _ _
def one (P:Graph)(a b:Axis)(x:Nat):=if a=b then 0 else marked P a x
def odd (P:Graph)(a b:Axis)(x:Nat):=if a=b then 0 else 1-defect P a b x
def bill (U W:Graph)(a b:Axis)(x:Nat):=
  if on U x a then max (defect U a b x) (defect W a b x) else 0
def contained (U W:Graph):=∀x∈V,∀a:Axis,on U x a=true→on W x a=true
theorem face (U W:Graph)(h:contained U W)(a b:Axis)(x:Nat)(hx:x∈V):
    2*four (bill U W) a b x+odd U a b x+odd W a b x≤
    four (one U) a b x+four (one W) a b x:=by
  have t:∀u v w z i j k l:Bool,(u=true→i=true)→(v=true→j=true)→
      (w=true→k=true)→(z=true→l=true)→
      let q:=(even (u,v,w,z)).toNat
      let r:=(even (i,j,k,l)).toNat
      let m:=max q r
      2*((if u then m else 0)+(if v then m else 0)+(if w then m else 0)+(if z then m else 0))+
        (1-q)+(1-r)≤u.toNat+v.toNat+w.toNat+z.toNat+(i.toNat+j.toNat+k.toNat+l.toNat):=by decide +kernel
  unfold four bill odd one
  simp only [Defect80.move, Defect80.swap U b a x, Defect80.swap W b a x]
  by_cases n:a=b
  · simp [defect,n]
  simp only [defect,if_neg n,if_neg (Ne.symm n)]
  exact t _ _ _ _ _ _ _ _ (h _ hx _) (h _ (small x b hx) _) (h _ hx _) (h _ (small x a hx) _)
theorem mass (P:Graph):totalP (one P)=14*edgeCount P:=by
  have c:∀a:Axis,total axes (fun b=>if a=b then 0 else 1)=7:=by decide +kernel
  have e(a:Axis)(x:Nat):total axes (fun b=>one P a b x)=7*marked P a x:=by
    unfold one marked;cases on P x a <;>simp [const,c]
  rw [bridge]
  simp only [Charge79.sum,e,scale]
  have t:=weight P;unfold Charge79.sum at t;omega
def burden (U W:Graph)(a:Axis)(x:Nat):=
  if on U x a then max (incident U a x) (incident W a x) else 0
theorem bills (U W:Graph):Charge79.sum (burden U W)≤totalP (bill U W):=by
  rw [bridge]
  apply Charge79.le
  intro a x _
  unfold burden bill
  cases e:on U x a
  · simp [e]
  simp only [e,↓reduceIte]
  apply Nat.max_le.mpr
  constructor
  · exact totalLe _ _ _ (fun b _=>Nat.le_max_left _ _)
  · exact totalLe _ _ _ (fun b _=>Nat.le_max_right _ _)
theorem unionBound (U W:Graph)(h:contained U W):
    8*Charge79.sum (burden U W)+totalP (odd U)+totalP (odd W)
      ≤56*(edgeCount U+edgeCount W):=by
  have z:=totalLe axes _ _ (fun a _=>totalLe axes _ _ (fun b _=>totalLe V _ _ (face U W h a b)))
  simp only [add,scale]at z
  change 2*totalP (four (bill U W))+totalP (odd U)+totalP (odd W)≤
      totalP (four (one U))+totalP (four (one W))at z
  rw [times,times,times,mass,mass] at z
  have := bills U W
  omega
theorem parity (g W:Graph)(p:Ledger80.represents g W):totalP (odd W)=scaled g:=by
  rw [bridge];apply totalCong;intro a _;apply totalCong;intro x hx
  apply totalCong;intro b _
  unfold odd defect
  by_cases n:a=b
  · simp [n]
  simp only [if_neg n,p x hx a b n]
  cases even (shape (on W) a b x) <;> rfl
def high (U W:Graph):=∀x∈V,∀a:Axis,on U x a=true→4≤incident W a x
theorem core (g U W:Graph)(p:Ledger80.represents g W)(du:edgeCount U=11)(dw:edgeCount W=15)
   (h:contained U W)(t:high U W)(d:8*57≤scaled g):
   totalP (odd U)≤8*37 :=by
  have z:=unionBound _ _ h
  rw [parity _ _ p,du,dw] at z
  have m(a:Axis)(x:Nat)(hx:x∈V):4*marked U a x≤burden U W a x:=by
    unfold marked burden
    cases e:on U x a
    · simp
    have:=t _ hx _ e
    simp;omega
  have q:=Charge79.le _ _ m
  simp only [Charge79.sum,scale]at q
  change 4*Charge79.sum (marked U)≤Charge79.sum (burden U W)at q
  rw [weight,du]at q
  omega
theorem noEleven (g W:Graph)(p:Ledger80.represents g W)(dw:edgeCount W=15)
   (d:8*57≤scaled g)
   (census:∀U,contained U W→edgeCount U=11→totalP (odd U)≤8*37→
       8*Charge79.sum (burden U W)+totalP (odd U)+scaled g≤56*26→¬high U W):
   ∀U,contained U W→edgeCount U=11→
      ∃a:Axis,∃x∈V,on U x a=true ∧ 4≤incident g a x :=by
  intro U h du
  apply Classical.byContradiction;intro no
  have t:high U W:=by
    intro x hx a hy
    have k:=Ledger80.complementary g W p a x hx
    have l:¬4≤incident g a x:=fun e=>no ⟨a,x,hx,hy,e⟩
    unfold Ledger80.loss at k
    omega
  have b:=unionBound U W h
  rw [parity _ _ p,du,dw]at b
  exact census U h du (core g U W p du dw h t d) b t
end Subset85
end

-- phase86/Slack86.lean
section
namespace Slack86
open Core75 Fold75 Degree75 Shared78 Defect80 Exchange85 Subset85
set_option maxHeartbeats 1500000
set_option maxRecDepth 5600

def union (g W:Graph)(x:Nat):=g x || W x
def A:=joint
def M (g W:Graph)(x:Nat):=(!g x) && W x
def price (J:Graph)(f:Shape→Nat)(a b:Axis)(x:Nat):=
  if a=b then 0 else f (shape (on J) a b x)
def canc (W:Graph)(a b:Axis)(x:Nat):=(four (one W) a b x)/2

theorem portions (g W:Graph):edgeCount (union g W)=edgeCount g+edgeCount (M g W) ∧
    edgeCount (A g W)+edgeCount (M g W)=edgeCount W:=by
  have q:marked (union g W)=(fun a x=>marked g a x+marked (M g W) a x):=by
    funext a x;unfold marked on union M
    cases g (addr x a)<;>cases W (addr x a)<;>rfl
  have t:marked W=(fun a x=>marked (A g W) a x+marked (M g W) a x):=by
    funext a x;unfold marked on A joint M
    cases g (addr x a)<;>cases W (addr x a)<;>rfl
  have r:=congrArg Charge79.sum q
  have s:=congrArg Charge79.sum t
  rw [Charge79.plus,weight,weight,weight]at r s
  omega

theorem censusJ (J:Graph):
    24*edgeCount J+8*Q (on J)+totalP (price J dn)=16384+totalP (price J up):=by
  let base:=fun(a b:Axis)=>if a=b then 512 else 256
  have h(a b:Axis):2*eqs (on J) a b+total V (price J dn a b)=
       base a b+total V (price J up a b):=by
    by_cases n:a=b
    · subst b
      have p:∀u:Bool,equal u u=1:=by decide +kernel
      unfold price; simp [eqs,base,p,const,vLen]
    unfold base price;rw [if_neg n];simp only [if_neg n]
    exact score _ (same J) a b
  have b:box base=18432:=by decide +kernel
  have e:=totalCong axes _ _ (fun a _=>totalCong axes _ _ (fun b _=>h a b))
  simp only [add,scale] at e
  change 2*gross (on J)+totalP (price J dn)=box base+totalP (price J up)at e
  rw [b,measured,countG]at e
  omega
theorem site (g W:Graph)(o:free g)(h:Ledger80.represents g W)
    (a b:Axis)(x:Nat)(hx:x∈V):
    2*(price (union g W) up a b x+canc (A g W) a b x)+odd W a b x≤four (one W) a b x:=by
  have t:∀u v w z i j k l:Bool,¬(u=true ∧ w=true ∧ z=true ∧ v=true)→
      even (u,v,w,z)=!(even (i,j,k,l))→
      2*(up (u||i,v||j,w||k,z||l) +
       ((u&&i).toNat+(v&&j).toNat+(w&&k).toNat+(z&&l).toNat)/2)+
      (1-(even (i,j,k,l)).toNat)≤i.toNat+j.toNat+k.toNat+l.toNat:=by decide +kernel
  unfold price canc odd four one defect
  by_cases n:a=b
  · simp [n]
  simp only [if_neg n,if_neg (Ne.symm n)]
  exact t _ _ _ _ _ _ _ _ (o x (List.mem_range.mp hx) a b n) (h x hx a b n)

theorem budget (g W:Graph)(o:free g)(h:Ledger80.represents g W)(e:edgeCount g=683):
    scaled g+16*(1+3*edgeCount (M g W)+Q (on (union g W)))+
       2*(totalP (price (union g W) dn)+totalP (canc (A g W)))≤56*edgeCount W:=by
  have k:=totalLe axes _ _ (fun a _=>totalLe axes _ _ (fun b _=>totalLe V _ _ (site _ _ o h a b)))
  simp only [add,scale] at k
  change 2*(totalP (price (union g W) up)+totalP (canc (A g W)))+
    totalP (odd W)≤totalP (four (one W))at k
  rw [Subset85.parity _ _ h,times,mass]at k
  have y:=censusJ (union g W)
  rw [(portions g W).1,e]at y
  omega

theorem tiers (g W:Graph)(o:free g)(h:Ledger80.represents g W)
    (e:edgeCount g=683)(t:edgeCount W=15)(r:5≤edgeCount (M g W)):
    scaled g≤8*73 ∧ (6≤edgeCount (M g W)→scaled g≤8*67) ∧
     (7≤edgeCount (M g W)→scaled g≤8*61):=by
  have q:=budget g W o h e
  omega
theorem additions (g W:Graph)(o:free g)(h:Ledger80.represents g W)
    (e:edgeCount g=683)(t:edgeCount W=15)(p:456≤scaled g):
    24*edgeCount (M g W)+8*Q (on (union g W))+totalP (price (union g W) dn)+
      totalP (canc (A g W))≤8*23 :=by
  have q:=budget g W o h e
  omega
theorem deletions (g W:Graph)(o:free g)(h:Ledger80.represents g W)
    (e:edgeCount g=683)(t:edgeCount W=15)(p:456≤scaled g)(r:5≤edgeCount (M g W)):
    ∃k:Nat,(k=5 ∨ k=6 ∨ k=7) ∧ edgeCount (M g W)=k ∧
      totalP (canc (A g W))≤8*(23-3*k) :=by
  have q:=additions g W o h e t p
  exact ⟨edgeCount (M g W),by omega,rfl,by omega⟩
theorem ledger (g W:Graph)(h:Ledger80.represents g W):
    2*totalP (canc W)+scaled g=56*edgeCount W:=by
  have t:∀u v w z:Bool,let x:=u.toNat+v.toNat+w.toNat+z.toNat
     2*(x/2)+(1-(even (u,v,w,z)).toNat)=x:=by decide +kernel
  have l(a b:Axis)(x:Nat):2*canc W a b x+odd W a b x=four (one W) a b x:=by
    unfold canc odd four one defect
    by_cases n:a=b
    · simp [n]
    simp only [if_neg n,if_neg (Ne.symm n)];exact t _ _ _ _
  have k:=totalCong axes _ _ (fun a _=>totalCong axes _ _ (fun b _=>totalCong V _ _ (fun x _=>l a b x)))
  simp only [add,scale]at k
  change 2*totalP (canc W)+totalP (odd W)=totalP (four (one W))at k
  rw [Subset85.parity _ _ h,times,mass]at k
  omega
theorem exact (g W:Graph)(h:Ledger80.represents g W)(d:scaled g=456)(t:edgeCount W=15):
    totalP (canc W)=8*24:=by
  have q:=ledger _ _ h
  omega
end Slack86
end

-- phase86/Depth86.lean
section
namespace Depth86
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
structure Inputs (g:Graph):Prop extends Cases85.Inputs g where
  nine:Cases85.closed g 17 9
  seven:Cases85.closed g 17 7
  five:Cases85.closed g 17 5
theorem fifteen (g:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=456)(p:Inputs g):
    (∀a,5≤value g a) ∧ ∃i H,Cases85.Case g H i 15 (value g i) ∧ value g i≤13 ∧
         colCost g H i≤4:=by
  obtain ⟨m,i,H,b⟩:=Cases85.fiveSeven g ok e d p.toInputs p.nine
  refine ⟨m,i,H,?_⟩
  rcases b with ⟨u,h⟩|⟨u,w|w⟩
  · have t:=u.cost
    have x:crossing g i=4*value g i:=(column g i).1
    exact ⟨u,h,short g H i u.near.1.1 (by omega) (by omega)⟩
  · rw [w]at u;exact False.elim (p.five i H u)
  · rw [w]at u;exact False.elim (p.seven i H u)
theorem allClosest (g H:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=456)
    (p:Inputs g)(h:Star81.nearest g H):distance g H=15:=by
  obtain ⟨_,i,K,c,_,_⟩:=fifteen g ok e d p
  have a:=c.near.1.2 H h.1
  have b:=h.2 K c.near.1.1
  have t:=c.cost
  omega
def scores (g:Graph):=∀(v:Nat),v≤13→v%2=1→∀i H,least g i→value g i=v→
    Star81.preferred g H i→17≤distance g H→3*edgeCount g≤2048
theorem ceiling (g K:Graph)(d:scaled g=456)(h:Star81.nearest g K)
    (f:17≤distance g K)(p:scores g):edgeCount g≤681:=by
  obtain ⟨i,m⟩:=argmin g
  obtain ⟨H,o,c⟩:=Star81.choose g K i h
  obtain ⟨n,a,z,b,j⟩:=physical g
  have u:=totalLe axes _ _ (fun l _=>m l)
  rw [const]at u
  change 8*value g i≤total axes (value g)at u
  have t:=j i
  have e:=p (value g i) (by omega) (by omega) i H m rfl o (by omega)
  omega
end Depth86
end

-- phase87/Five87.lean
section
namespace Five87
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
open Shore81
def low (g H:Graph)(i:Axis):=min (edits g H i true) (edits g H i false)
def flat (g H:Graph)(i:Axis)(n:Nat):=colCost g H i=0 ∧
  low g H i=n ∧ slots i (Anchor81.commonSlot g H i)=20
theorem cover (g H:Graph)(i:Axis)(c:Cases85.Case g H i 15 5):
  (0<colCost g H i ∧ colCost g H i≤3 ∧ 6≤low g H i) ∨
  flat g H i 5 ∨ flat g H i 6 ∨ flat g H i 7:=by
  have f(s:Bool):Copy81.fixed H i s:=fun x hx _ a b ne _ _=>c.near.1.1 x hx a b ne
  have e:=c.cost
  have a:=c.count
  have q:=Shore81.split g H i
  by_cases z:colCost g H i=0
  · have m:=c.flat z
    have r:=floor g H H i true c.near.1 (f true)
    have s:=floor g H H i false c.near.1 (f false)
    right
    unfold flat low
    omega
  have r:=strict g H H i true c.near (by omega) (f true)
  have s:=strict g H H i false c.near (by omega) (f false)
  left
  unfold low
  omega
def rejected (g:Graph)(n:Nat):=∀i H,Cases85.Case g H i 15 5→¬flat g H i n
structure Finite (g:Graph):Prop where
  arms:∀i H,Cases85.Case g H i 15 5→ 0<colCost g H i→colCost g H i≤3→6≤low g H i→False
  five:rejected g 5
  six:rejected g 5→rejected g 6
  seven:rejected g 5→rejected g 6→rejected g 7
theorem excluded (g:Graph)(p:Finite g):Cases85.closed g 15 5:=by
  intro i H t
  rcases cover _ _ _ t with ⟨z,u,v⟩|x|x|x
  · exact p.arms _ _ t z u v
  · exact p.five _ _ t x
  · exact p.six p.five _ _ t x
  · exact p.seven p.five (p.six p.five) _ _ t x
theorem seven (g:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=456)
   (p:Depth86.Inputs g)(q:Finite g): (∀i,7≤value g i) ∧
   ∃i H,Cases85.Case g H i 15 (value g i) ∧ value g i≤13 ∧ colCost g H i≤4:=by
  obtain ⟨a,i,H,h,u,v⟩:=Depth86.fifteen g ok e d p
  refine ⟨?_,i,H,h,u,v⟩
  have k:value g i≠5:=by
    intro z
    rw [z]at h
    exact excluded _ q i H h
  obtain ⟨n,b,z,j,t⟩:=physical g
  have f:=t i
  have l:=a i
  intro x
  have m:=h.leastV x
  omega
end Five87
end

-- phase88/Seven88.lean
section
namespace Seven88
open Core75 Degree75 Fold75 Shared78 Project80 Columns79 Budget81 Defect80 Parity81 Threshold81
open Shore81
def low (g H:Graph)(i:Axis):=min (edits g H i true) (edits g H i false)
def flat (g H:Graph)(i:Axis)(n:Nat):=colCost g H i=0 ∧
  low g H i=n ∧ slots i (Anchor81.commonSlot g H i)=16
theorem cover (g H:Graph)(i:Axis)(c:Cases85.Case g H i 15 7):
  (0<colCost g H i ∧ colCost g H i≤5 ∧ 5≤low g H i) ∨
  flat g H i 4 ∨ flat g H i 5 ∨ flat g H i 6 ∨ flat g H i 7:=by
  have f(s:Bool):Copy81.fixed H i s:=fun x hx _ a b ne _ _=>c.near.1.1 x hx a b ne
  have e:=c.cost
  have a:=c.count
  have q:=Shore81.split g H i
  by_cases z:colCost g H i=0
  · have m:=c.flat z
    have r:=floor g H H i true c.near.1 (f true)
    have s:=floor g H H i false c.near.1 (f false)
    right
    unfold flat low
    omega
  have r:=strict g H H i true c.near (by omega) (f true)
  have s:=strict g H H i false c.near (by omega) (f false)
  left
  unfold low
  omega
def rejected (g:Graph)(n:Nat):=∀i H,Cases85.Case g H i 15 7→¬flat g H i n
structure Finite (g:Graph):Prop where
  arms:∀i H,Cases85.Case g H i 15 7→ 0<colCost g H i→colCost g H i≤5→5≤low g H i→False
  four:rejected g 4
  five:rejected g 4→rejected g 5
  six:rejected g 4→rejected g 5→rejected g 6
  seven:rejected g 4→rejected g 5→rejected g 6→rejected g 7
theorem excluded (g:Graph)(p:Finite g):Cases85.closed g 15 7:=by
  intro i H t
  have e:=p.four
  have l:=p.five e
  have m:=p.six e l
  rcases cover _ _ _ t with ⟨z,u,v⟩|x|x|x|x
  · exact p.arms _ _ t z u v
  · exact e _ _ t x
  · exact l _ _ t x
  · exact m _ _ t x
  · exact p.seven e l m _ _ t x
theorem nine (g:Graph)(ok:free g)(e:edgeCount g=683)(d:scaled g=456)
   (p:Depth86.Inputs g)(old:Five87.Finite g)(q:Finite g): (∀i,9≤value g i) ∧
   ∃i H,Cases85.Case g H i 15 (value g i) ∧ value g i≤13 ∧ colCost g H i≤4:=by
  obtain ⟨a,i,H,h,u,v⟩:=Five87.seven g ok e d p old
  refine ⟨?_,i,H,h,u,v⟩
  have k:value g i≠7:=by
    intro z
    rw [z]at h
    exact excluded _ q i H h
  obtain ⟨n,b,z,j,t⟩:=physical g
  have f:=t i
  have l:=a i
  intro x
  have m:=h.leastV x
  omega
end Seven88
end

-- phase88/flat/Parity88.lean
section
namespace Parity88

/-- Parities of edits and of deletions in two disjoint blocks, at a square. -/
structure Entry where
  odd : Bool
  left : Bool
  right : Bool
  touched : Bool

def cost (f : Entry) : Nat :=
  (f.touched && (xor f.odd (xor f.left f.right))).toNat
def leftCost (f : Entry) : Nat := (!f.odd && f.left).toNat
def rightCost (f : Entry) : Nat := (!f.odd && f.right).toNat
def tripleCost (f : Entry) : Nat := f.odd.toNat

theorem perFace (f : Entry) :
    cost f ≤ tripleCost f + leftCost f + rightCost f := by
  obtain ⟨a,b,c,d⟩ := f
  revert a b c d
  decide +kernel

def count (F : List Entry) (h : Entry → Nat) := (F.map h).sum

theorem total (F : List Entry) :
    count F cost ≤ count F tripleCost + count F leftCost + count F rightCost := by
  induction F with
  | nil => simp [count]
  | cons x xs ih =>
    have h := perFace x
    simp only [count, List.map_cons, List.sum_cons] at *
    omega

/-- Bound on the lower block's net cost given the higher block. -/
theorem admissible (F : List Entry) (l r : Nat)
    (h : 1 + 3*(l+r) ≤ count F cost) :
    1 - (count F tripleCost : Int) - ((count F rightCost : Int) - 3*r) ≤
      (count F leftCost : Int) - 3*l := by
  have := total F
  omega

/-- Shared-square correction for inserting two new exterior edits.
    A square that is already odd gives the opposite sign. -/
theorem twoEdits (x a b : Bool) :
    (xor x (xor a b)).toNat + 2*((x&&a).toNat+(x&&b).toNat+(a&&b).toNat) =
       x.toNat + a.toNat + b.toNat + 4*(x&&a&&b).toNat := by
  revert x a b
  decide +kernel

end Parity88
end

-- phase87/q1/Price87.lean
section
namespace Price87
open Rect85
set_option maxHeartbeats 350000

/-- A disjoint list of conflicts for a real choice of sites. -/
structure ProofOfLoss (keep : Nat → Bool) (sites : List Nat) where
  pairs : List (Nat × Nat)
  rest : List Nat
  cover : (endpoints pairs ++ rest).Perm sites
  clean : ∀ p ∈ pairs, ¬ (keep p.1 = true ∧ keep p.2 = true)

theorem lengthEnd (p : List (Nat × Nat)) : (endpoints p).length = 2 * p.length := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [endpoints, List.length_cons, ih]; omega

theorem lengthProof {s v} (m : ProofOfLoss s v) :
    2 * m.pairs.length + m.rest.length = v.length := by
  have h := m.cover.length_eq
  simpa only [List.length_append, lengthEnd] using h

theorem charge {s v} (m : ProofOfLoss s v) :
    count s v + m.pairs.length ≤ v.length := by
  have h := (exposed s v m.rest m.pairs m.cover m.clean).1
  have k := lengthProof m
  omega

/-- One common-graph and one original-label matching on the same join sites.
    The scalar floor may be the minimum of the original label prices. -/
structure Chamber where
  sites : List Nat
  width : sites.length = 32
  keep : Nat → Bool
  common : ProofOfLoss keep sites
  original : ProofOfLoss keep sites
  price : Nat
  lower : price ≤ original.pairs.length

def loss (u : Chamber) := max u.common.pairs.length u.price
def kept (u : Chamber) := count u.keep u.sites
def force (u : Chamber) (x : Nat) : Prop :=
  loss u = u.common.pairs.length ∧
    ∃ m : ProofOfLoss u.keep u.sites, m.pairs.length = u.common.pairs.length ∧ x ∈ m.rest

theorem chamber (u : Chamber) : kept u + loss u ≤ 32 := by
  have a := charge u.common
  have b := charge u.original
  have c := u.lower
  have d := u.width
  unfold kept loss
  omega

theorem unforced (u : Chamber) (hi : u.common.pairs.length < u.price) :
    ∀ x, ¬ force u x := by
  intro x h
  have eq := h.1
  unfold loss at eq
  omega

theorem tight (u : Chamber) (e : kept u + loss u = 32) (x : Nat) (f : force u x) :
    u.keep x = true := by
  obtain ⟨q,m,h,hx⟩ := f
  have a := lengthProof m
  have d := u.width
  unfold kept at e
  exact (exposed _ _ _ _ m.cover m.clean).2 (by omega) x hx

def fourSum (f : Chamber → Nat) (u v w z : Chamber) := f u + f v + f w + f z
theorem four (u v w z : Chamber) (joins : 85 ≤ fourSum kept u v w z) :
    fourSum loss u v w z ≤ 43 ∧
    (fourSum loss u v w z = 43 → ∀ t ∈ [u,v,w,z], ∀ x, force t x → t.keep x = true) := by
  have a := chamber u
  have b := chamber v
  have c := chamber w
  have d := chamber z
  unfold fourSum at *
  refine ⟨by omega, ?_⟩
  intro sat t mem x h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  have ok : kept t + loss t = 32 := by
    rcases mem with rfl | rfl | rfl | rfl <;> omega
  exact tight t ok x h

/-- Two ways to split the same halves. Only the disjoint halves are summed. -/
theorem twoViews (a b c d e f g h : Chamber)
    (left : kept a + kept b = kept e + kept f)
    (right : kept c + kept d = kept g + kept h)
    (joins : 85 ≤ fourSum kept a b c d) :
    max (loss a + loss b) (loss e + loss f) +
    max (loss c + loss d) (loss g + loss h) ≤ 43 := by
  have a1 := chamber a
  have b1 := chamber b
  have c1 := chamber c
  have d1 := chamber d
  have e1 := chamber e
  have f1 := chamber f
  have g1 := chamber g
  have h1 := chamber h
  unfold fourSum at joins
  omega
theorem mixed (a b c d : Nat) (ab : a+b ≤ 43) (cd : c+d ≤ 43) :
    max a c + max b d ≤ 43 ↔ a+d ≤ 43 ∧ c+b ≤ 43 := by omega
end Price87
end

-- phase88/q4/Path88.lean
section

namespace Path88
open Price87 Rect85
set_option maxHeartbeats 350000

/-- The banned sites have a far copy and are forced on both outer joins
at saturation. A matching on the remaining sites defeats the link quota. -/
structure Blocked (x y : Chamber) where
  allSites : List Nat
  remaining : List Nat
  banned : List Nat
  cover : (banned ++ remaining).Perm allSites
  link : Nat → Bool
  far : Nat → Bool
  forbidden : ∀ p ∈ banned, far p = true ∧ force x p ∧ force y p
  clean : ∀ p ∈ banned, ¬ (far p = true ∧ x.keep p = true ∧
    y.keep p = true ∧ link p = true)
  matching : ProofOfLoss link remaining
  lo : Nat
  necessary : lo ≤ count link allSites
  expensive : remaining.length < lo + matching.pairs.length

private theorem drop (s : Nat → Bool) (l r : List Nat)
    (h : ∀ p ∈ l, s p = false) : count s (l ++ r) = count s r := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have z := h x (by simp)
    have a := ih (fun t ht => h t (by simp [ht]))
    simpa [count, z] using a

theorem obstruction {x y : Chamber} (b : Blocked x y)
    (fx : ∀ p, force x p → x.keep p = true)
    (fy : ∀ p, force y p → y.keep p = true) : False := by
  have ban : ∀ p ∈ b.banned, b.link p = false := by
    intro p hp
    obtain ⟨a,c,d⟩ := b.forbidden p hp
    cases e : b.link p
    · rfl
    · exact False.elim (b.clean p hp ⟨a,fx p c,fy p d,e⟩)
  have c := charge b.matching
  have l := b.necessary
  have h := b.expensive
  rw [← count_perm b.link b.cover, drop b.link _ _ ban] at l
  omega

/-- One obstruction at simultaneous neighbor minima buys one strict unit. -/
theorem strict (x y z d : Chamber) (l r : Nat)
    (j : 85 ≤ fourSum kept x y z d)
    (a : l ≤ loss y) (b : r ≤ loss z)
    (condition : loss y = l → loss z = r →
      Nonempty (Blocked x y) ∨ Nonempty (Blocked x z)) :
    loss d + loss x + l + r + 1 ≤ 43 := by
  obtain ⟨bound,sat⟩ := four x y z d j
  by_cases h : fourSum loss x y z d = 43 ∧ loss y = l ∧ loss z = r
  · obtain ⟨e,u,v⟩ := h
    have f := sat e
    rcases condition u v with ⟨⟨w⟩⟩ | ⟨⟨w⟩⟩
    · exact False.elim (obstruction w (f x (by simp)) (f y (by simp)))
    · exact False.elim (obstruction w (f x (by simp)) (f z (by simp)))
  · unfold fourSum at bound h
    omega

/-- The sorted suffix includes its unfinished first midpoint. -/
theorem suffix (x y z d : Chamber) (p m l r : Nat)
    (j : 85 ≤ fourSum kept x y z d)
    (doneOrSorted : loss d ≤ p ∨ m ≤ loss x)
    (a : l ≤ loss y) (b : r ≤ loss z) :
    loss d ≤ max p (43 - m - l - r) := by
  have bnd := (four x y z d j).1
  unfold fourSum at bnd
  omega

end Path88
end

-- phase88/Tiers88.lean
section
namespace Tiers88
open Core75 Fold75 Degree75 Shared78 Defect80 Exchange85 Subset85 Slack86
def equal (g W:Graph):= Q (on (union g W))=0 ∧ totalP (price (union g W) dn)=0 ∧
  totalP (canc (A g W))=0
theorem zero (g W:Graph)(o:free g)(h:Ledger80.represents g W)
  (e:edgeCount g=683)(t:edgeCount W=15)
  (b:scaled g+48*edgeCount (M g W)=8*103):equal g W:=by
  have z:=budget g W o h e
  unfold equal
  omega
theorem optimal (g W:Graph)(o:free g)(h:Ledger80.represents g W)
  (e:edgeCount g=683)(t:edgeCount W=15)(r:edgeCount (M g W)=7)
  (floor:8*57≤scaled g)(reject:scaled g=8*61→¬equal g W):
   scaled g=8*57∨scaled g=8*59:=by
  have z:=budget g W o h e
  obtain ⟨n,a,p,_⟩:=Parity81.physical g
  have no:scaled g≠8*61:=by
    intro x
    exact reject x (zero _ _ o h e t (by omega))
  omega
end Tiers88
end

-- phase88/Ring88.lean
section
namespace Ring88
open Core75
set_option maxHeartbeats 40000000
set_option maxRecDepth 100000
abbrev J:=Fin 4
abbrev K:=Fin 3
def rows:=List.finRange 4
def ts:=List.finRange 3
def loc (j:J):=2^(j.val+1)
def arm (j:J):=8*loc j
def exterior (t:K)(q:K):=
  if q.val=0 then 8*2^(5+t.val) else if q.val=1 then 5+t.val else 13+t.val
def path (j:J)(t q:K):=arm j+exterior t q
def high (e:Nat):=e/8+2^(e%8)
def co (e f:Nat):Bool:=
  let x:=e/8; let y:=f/8
  if e%8=f%8 then
    let a:=x ^^^ y
    a != 0 && ((a &&& (a-1))==0)
  else x==y || x==high f || high e==y || high e==high f
def shot (e:Nat)(j:J)(t:K):Bool:=co e (path j t 0)||co e (path j t 1)||co e (path j t 2)
def local₀ (e:Nat):Bool:=
  (e==0) || (1≤e && e≤4) || (9≤e && e≤12) || rows.any (fun j=>arm j==e)
def center (e:Nat):Bool:=ts.any (fun t=>ts.any (fun q=>exterior t q==e))
def valid (e:Nat):Bool:= !((e/8).testBit (e%8)) && !local₀ e
def gap (b:Bool)(x:Nat):= ((x==2)||(x==(if b then 5 else 3))).toNat
def need (b:Bool)(e:Nat):=3-gap b (e/8)-gap b (high e)
def stock (b:Bool)(j:J):=need b (arm j)-1
def cap (b:Bool)(e:Nat):= (co e 0).toNat+total rows
  (fun j=>min (stock b j) (total ts (fun t=>(shot e j t).toNat)))
theorem cells:∀j:J,∀t q:K,∀r s:K,
  co (exterior r s) (path j t q)=true→exterior r s=exterior t q:=by decide +kernel
theorem stockSum:∀b:Bool,total rows (stock b)=6:=by decide +kernel
theorem exteriorNeed:∀b:Bool,∀r s:K,need b (exterior r s)=3:=by decide +kernel
theorem plan:∀e:Fin 2048,valid e.val=true→center e.val=false→
   ∀b:Bool,cap b e.val<need b e.val:=by decide +kernel
end Ring88
end

-- phase88/Budget88.lean
section
namespace Budget88
open Ring88 Core75
abbrev Board:=J→K→Option K
def mark (m:Board)(j:J)(t:K):=(m j t).isSome.toNat
def hit (m:Board)(e:Nat)(j:J)(t:K):Bool:=
    match m j t with | none=>false | some q=>co e (path j t q)
def price (m:Board)(e:Nat):=total rows fun j=>total ts fun t=>(hit m e j t).toNat
def bounded (m:Board)(b:Bool):=∀j,total ts (mark m j)≤stock b j
def eligible (m:Board)(b:Bool)(e:Nat):=e<2048 ∧ valid e=true ∧
   need b e≤(co e 0).toNat+price m e
theorem shotAny (e:Nat)(j:J)(t q:K)(h:co e (path j t q)=true):shot e j t=true:=by
  have qcases:∀v:K,v=0∨v=1∨v=2:=by decide +kernel
  rcases qcases q with z|z|z <;> subst q <;> simp [shot,h]
theorem reach (m:Board)(b:Bool)(e:Nat)(p:bounded m b)(h:eligible m b e):
   center e=true ∧ 2≤price m e:=by
  have u(j:J)(t:K):(hit m e j t).toNat≤mark m j t ∧
        (hit m e j t).toNat≤(shot e j t).toNat:=by
    unfold hit mark
    cases m j t with
    | none=>simp
    | some q=>
      cases v:co e (path j t q)
      · simp [v]
      · simp [v,shotAny _ _ _ _ v]
  have q:price m e≤total rows (fun j=>min (stock b j) (total ts (fun t=>(shot e j t).toNat))):=by
    apply totalLe
    intro j _
    have a:=totalLe ts _ _ (fun t _=>(u j t).1)
    have c:=totalLe ts _ _ (fun t _=>(u j t).2)
    have z:=p j
    omega
  have k:center e=true:=by
    cases z:center e
    · have w:=plan ⟨e,h.1⟩ h.2.1 z b
      change cap b e<need b e at w
      unfold cap at w
      have y:=h.2.2
      omega
    rfl
  obtain ⟨r,_,w⟩:=List.any_eq_true.mp k
  obtain ⟨s,_,l⟩:=List.any_eq_true.mp w
  have a:need b e=3:=by rw [←eq_of_beq l,exteriorNeed]
  have c:∀k:Bool,k.toNat≤1:=by decide
  have y:=c (co e 0)
  have t:=h.2.2
  exact ⟨k,by omega⟩

@[simp] theorem nullsum (l:List α):(l.map (fun _=>0:α→Nat)).sum=0:=by
  induction l with
  | nil=>rfl
  | cons a l ih=>simp [ih]
theorem exchange (u:List α)(v:List β)(f:α→β→Nat):
 total u (fun a=>total v (f a))=total v (fun b=>total u (fun a=>f a b)):=by
  induction u with
  | nil=>simp [total]
  | cons a u ih=>
    change total v (f a)+total u (fun a=>total v (f a))=
       total v (fun b=>f a b+total u (fun a=>f a b))
    rw [add,ih]
theorem unique (es:List Nat)(h:es.Nodup)(f:Nat→Bool)(v:Nat)
   (k:∀e∈es,f e=true→e=v):total es (fun e=>(f e).toNat)≤1:=by
  induction es with
  | nil=>simp [total]
  | cons a l ih=>
    obtain ⟨i,u⟩:=List.nodup_cons.mp h
    have p:=ih u (fun e he=>k e (by simp [he]))
    change (f a).toNat+total l (fun e=>(f e).toNat)≤1
    cases t:f a
    · simpa [t]using p
    have y:=k a (by simp) t
    have w:total l (fun e=>(f e).toNat)=total l (fun _=>0):=by
      apply totalCong
      intro e he
      cases q:f e
      · rfl
      have z:=k e (by simp [he]) q
      have eq:e=a:=z.trans y.symm
      exact False.elim (i (eq ▸ he))
    rw [w];simp [total]
theorem usage (m:Board)(b:Bool)(p:bounded m b)(es:List Nat)(h:es.Nodup)
   (k:∀e∈es,eligible m b e):total es (price m)≤6:=by
  have w(j:J)(t:K):total es (fun e=>(hit m e j t).toNat)≤mark m j t:=by
    cases u:m j t with
    | none=>simp [total,mark,hit,u]
    | some q=>
      have x:mark m j t=1:=by simp [mark,u]
      rw [x]
      apply unique es h (fun e=>hit m e j t) (exterior t q)
      intro e he yes
      obtain ⟨r,_,y⟩:=List.any_eq_true.mp (reach _ _ _ p (k e he)).1
      obtain ⟨s,_,z⟩:=List.any_eq_true.mp y
      have b0:=eq_of_beq z
      rw [←b0]at yes ⊢
      exact cells _ _ _ _ _ (by simpa [hit,u] using yes)
  have a(j:J):total es (fun e=>total ts (fun t=>(hit m e j t).toNat))≤stock b j:=by
    rw [exchange]
    exact Nat.le_trans (totalLe ts _ _ (fun t _=>w j t)) (p j)
  have z:=totalLe rows _ _ (fun j _=>a j)
  rw [stockSum,exchange]at z
  change total es (price m)≤6 at z
  exact z
theorem sufficient (m:Board)(b:Bool)(p:bounded m b)(es:List Nat)(h:es.Nodup)
   (k:∀e∈es,eligible m b e):es.length≤3:=by
  have lo:=totalLe es _ _ (fun e he=>(reach _ _ _ p (k e he)).2)
  have z:=usage m b p es h k
  have ar:∀us:List Nat,total us (fun _=>2)=2*us.length:=by
    intro us;induction us with
    | nil=>rfl
    | cons a u q=>simp only [total,List.map_cons,List.sum_cons,List.length_cons]at q ⊢;omega
  rw [ar]at lo
  omega
end Budget88
end

-- phase88/Four88.lean
section
namespace Four88
open Ring88 Core75 Budget88
set_option maxHeartbeats 1400000
def used (m:Board)(j:J):=total ts (mark m j)
theorem radial (m:Board)(inside outside degree:J→Nat)(missing spare:Nat)
  (needDeg:40≤total rows degree+missing)(limit:missing≤2)
  (arms:∀j,degree j=2+inside j+outside j)
  (inner:total rows inside≤12)(inc:∀j,outside j≤3+used m j)
  (avail:total rows (used m)+spare≤6):
  total rows (used m)=6 ∧ spare=0 ∧ missing=2 ∧ total rows degree=38:=by
  have h:=totalLe rows _ _ (fun j _=>inc j)
  have k:=totalCong rows _ _ (fun j _=>arms j)
  simp only [add,Core75.const]at h k
  have b:rows.length=4:=rfl
  omega
theorem pin (xs:List α)(f g:α→Nat)(h:∀x∈xs,f x≤g x)
  (s:total xs f=total xs g):∀x∈xs,g x≤f x:=by
  induction xs with
  | nil=>simp
  | cons x l ih=>
    have q:=h x (by simp)
    have a:∀i∈l,f i≤g i:=fun i t=>h i (by simp [t])
    have j:=totalLe _ _ _ a
    change f x+total l f=g x+total l g at s
    have r:=ih a (by omega)
    intro y e
    rcases List.mem_cons.mp e with e|e
    · subst y;omega
    exact r _ e
theorem support (m:Board)(inside outside degree:J→Nat)(b:Bool)
  (mass:total rows (used m)=6)
  (arms:∀j,degree j=2+inside j+outside j)
  (small:∀j,inside j≤3)(inc:∀j,outside j≤3+used m j)
  (lower:∀j,8+stock b j≤degree j):bounded m b:=by
  have w(j:J):stock b j≤used m j:=by
    have s:=small j
    have p:=inc j
    have a:=arms j
    have l:=lower j
    omega
  have h:=pin rows _ _ (fun j _=>w j) ((stockSum b).trans mass.symm)
  have allJ:∀j:J,j∈rows:=by decide +kernel
  exact fun j=>h j (allJ j)
theorem exclusion (m:Board)(inside outside degree:J→Nat)(missing spare:Nat)
  (needDeg:40≤total rows degree+missing)(limit:missing≤2)
  (arms:∀j,degree j=2+inside j+outside j)
  (inner:total rows inside≤12)(inc:∀j,outside j≤3+used m j)
  (avail:total rows (used m)+spare≤6)
  (small:spare=0→∀j,inside j≤3)
  (extra:spare=0→missing=2→∃b, (∀j,8+stock b j≤degree j) ∧
      ∃es:List Nat,es.Nodup ∧ 4≤es.length ∧ ∀e∈es,eligible m b e):False:=by
  obtain ⟨a,z,d,_⟩:=radial m inside outside degree missing spare needDeg limit arms inner inc avail
  obtain ⟨b,lo,es,p,t,w⟩:=extra z d
  have u:=support m inside outside degree b a arms (small z) inc lo
  have k:=Budget88.sufficient m b u es p w
  omega
end Four88
end

-- phase88/NoSpoke88.lean
section

namespace NoSpoke88
open Ring88 Budget88 Core75
set_option maxHeartbeats 500000

/-- Address of the ordinary j-spoke at the tip over x (false) or y (true). -/
def tip (t : K) (j : J) (side : Bool) :=
  8 * (2^(5+t.val) + side.toNat) + j.val + 1

/-- Data of the old graph on the t-column of the radial board.
The first two equations express oddness with the selected central and
ordinary spokes. Each tip has a j-spoke since its degree is at least 5. -/
structure Column (m : Board) (t : K) where
  H : Nat → Bool
  square : H (exterior t 0) = xor (H (exterior t 1)) (H (exterior t 2))
  left : ∀ j, H (tip t j false) = xor (H (exterior t 1)) (H (path j t 1))
  right : ∀ j, H (tip t j true) = xor (H (exterior t 2)) (H (path j t 2))
  occupied : ∀ j, H (path j t 1) = true ∨ H (path j t 2) = true
  marked : ∀ j q, m j t = some q → H (path j t 1) = true ∧ H (path j t 2) = true
  hasTip : ∀ s, ∃ j, H (tip t j s) = true

variable {m : Board} {t : K}

def pivot (c : Column m t) : Bool := c.H (exterior t 1) || c.H (exterior t 2)

/-- Three old edges of the square through the prospective extra and row j.
For a lateral one old center j-spoke is present by assumption. -/
def block (c : Column m t) (q : K) (j : J) : Bool :=
  c.H (path j t q) &&
    (if q = 0 then c.H (tip t j false) && c.H (tip t j true)
     else if q = 1 then c.H (tip t j false) else c.H (tip t j true))

def number (c : Column m t) (q : K) := total rows (fun j => (block c q j).toNat)

/-- Every original blocker must receive a deletion. The only possible
peripheral deletion is its row translate. The count premise allows the
central square once when a center spoke is selected. -/
structure Extra (c : Column m t) (q : K) : Prop where
  missing : c.H (exterior t q) = false
  pay : ∀ j, block c q j = true → m j t = some q
  lower : (if pivot c then 3 else 4) ≤ (pivot c).toNat + number c q

private theorem opp (a b : Bool) (occ : a = true ∨ b = true)
    (tipYes : xor true a = true) : a = false ∧ b = true := by
  cases a <;> cases b <;> simp_all

theorem lateralLeft (c : Column m t) (h : Extra c 1) :
    c.H (exterior t 2) = false := by
  cases e : c.H (exterior t 2)
  · rfl
  · obtain ⟨j,w⟩ := c.hasTip true
    rw [c.right j,e] at w
    obtain ⟨a,b⟩ := opp _ _ (c.occupied j).symm w
    have v : block c 1 j = true := by simp [block,c.left j,h.missing,b]
    have no := (c.marked j 1 (h.pay j v)).2
    rw [a] at no
    contradiction

theorem lateralRight (c : Column m t) (h : Extra c 2) :
    c.H (exterior t 1) = false := by
  cases e : c.H (exterior t 1)
  · rfl
  · obtain ⟨j,w⟩ := c.hasTip false
    rw [c.left j,e] at w
    obtain ⟨a,b⟩ := opp _ _ (c.occupied j) w
    have v : block c 2 j = true := by simp [block,c.right j,h.missing,b]
    have no := (c.marked j 2 (h.pay j v)).1
    rw [a] at no
    contradiction

theorem parallel (c : Column m t) (h : Extra c 0) : pivot c = false := by
  have sq := c.square
  rw [h.missing] at sq
  cases a : c.H (exterior t 1) <;> cases b : c.H (exterior t 2)
  · simp [pivot,a,b]
  · simp [a,b] at sq
  · simp [a,b] at sq
  · have z (j : J) : block c 0 j = false := by
      rcases c.occupied j with l | r
      · simp [block,c.left j,l,a]
      · simp [block,c.right j,r,b]
    have g := h.lower
    simp [pivot,number,z,a,b,Core75.const] at g

theorem noSpoke (c : Column m t) (q : K) (h : Extra c q) : pivot c = false := by
  have cases₃ : ∀ z : K,z=0 ∨ z=1 ∨ z=2 := by decide +kernel
  rcases cases₃ q with rfl | rfl | rfl
  · exact parallel c h
  · simp [pivot,h.missing,lateralLeft c h]
  · simp [pivot,h.missing,lateralRight c h]

private theorem cover (xs : List α) (f : α → Nat) (x : α) (h : x ∈ xs) :
    f x ≤ total xs f := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    change f x ≤ f a + total xs f
    rcases List.mem_cons.mp h with rfl | z
    · omega
    · have k := ih z
      omega

theorem four (m : Board) (t q : K) (c : Column m t) (h : Extra c q) :
    4 ≤ price m (exterior t q) := by
  have g := h.lower
  rw [noSpoke c q h] at g
  have a : 4 ≤ number c q := by simpa using g
  have cell : ∀ j : J,∀ u v : K,co (exterior u v) (path j u v) = true := by decide +kernel
  have mem : ∀ u : K,u ∈ ts := by decide +kernel
  apply Nat.le_trans a
  apply totalLe
  intro j _
  let f := fun r => (hit m (exterior t q) j r).toNat
  have ub := cover ts f t (mem t)
  change (block c q j).toNat ≤ total ts f
  cases v : block c q j
  · exact Nat.zero_le _
  · have p : f t = 1 := by simp [f,hit,h.pay j v,cell]
    rw [p] at ub
    exact ub


/-- Two transverse arms of an original j-blocker. -/
def arm₁ (c : Column m t) (q : K) (j : J) : Bool :=
  if q = 0 then c.H (tip t j false) else true

def arm₂ (c : Column m t) (q : K) (j : J) : Bool :=
  if q = 1 then c.H (tip t j false) else c.H (tip t j true)

def centerArms (c : Column m t) (q : K) :=
  if q = 0 then (c.H (exterior t 1)).toNat + (c.H (exterior t 2)).toNat
  else 1 + (c.H (exterior t 0)).toNat

def sideArms (c : Column m t) (q : K) :=
  total rows fun j => (arm₁ c q j).toNat + (arm₂ c q j).toNat

/-- Count the seven transverse pairs with the extra missing.
The two remaining K pairs contribute at most two arms in total since
neither can have a deletion paying for a blocker. -/
theorem lower (c : Column m t) (q : K) (rest : Nat)
    (lastTwo : rest ≤ 2)
    (degrees : (if q = 0 then 10 else 11) ≤ centerArms c q + sideArms c q + rest)
    (oddRows : ∀ j, arm₁ c q j = true → arm₂ c q j = true →
         c.H (path j t q) = true) :
    (if pivot c then 3 else 4) ≤ (pivot c).toNat + number c q := by
  have eqn (j : J) : block c q j =
      (c.H (path j t q) && (arm₁ c q j && arm₂ c q j)) := by
    have opts : ∀ v : K, v=0 ∨ v=1 ∨ v=2 := by decide +kernel
    rcases opts q with rfl | rfl | rfl <;> simp [block,arm₁,arm₂]
  have one (j : J) :
      (arm₁ c q j).toNat + (arm₂ c q j).toNat ≤ 1 + (block c q j).toNat := by
    rw [eqn j]
    cases a : arm₁ c q j <;> cases b : arm₂ c q j
    · simp
    · simp
    · simp
    · simp [oddRows j a b]
  have h := totalLe rows _ _ (fun j _ => one j)
  change sideArms c q ≤ total rows (fun j => 1 + (block c q j).toNat) at h
  rw [Core75.add, Core75.const] at h
  change sideArms c q ≤ 4 + number c q at h
  have cost : centerArms c q ≤ (if q = 0 then 2 * (pivot c).toNat
              else 1 + (pivot c).toNat) := by
    unfold centerArms pivot
    rw [c.square]
    by_cases eq : q = 0 <;> cases c.H (exterior t 1) <;>
      cases c.H (exterior t 2) <;> simp [eq]
  by_cases eq : q = 0 <;> cases p : pivot c <;>
    simp [eq,p] at cost degrees h ⊢ <;> omega


def e₁ (t q : K) (j : J) :=
  if q = 0 then tip t j false else if q = 1 then 1+j.val else 9+j.val
def e₂ (t q : K) (j : J) := if q = 1 then tip t j false else tip t j true

/-- Physical addresses of the two transverse ordinary arms are outside
the entire permitted removal set. -/
private theorem regular : ∀ (t q : K) (j : J),
    1 ≤ e₁ t q j % 8 ∧ e₁ t q j % 8 ≤ 4 ∧
    1 ≤ e₂ t q j % 8 ∧ e₂ t q j % 8 ≤ 4 := by decide +kernel

private theorem special : ∀ (t q : K) (j : J),
    path j t q ≠ 0 ∧ ¬ (1 ≤ path j t q % 8 ∧ path j t q % 8 ≤ 4) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
private theorem inj : ∀ (j a : J) (t q b d : K),
    path j t q = path a b d → j = a ∧ t = b ∧ q = d := by decide +kernel

/-- The deletion at a ray is compulsory when the old graph blocked the
additional exterior edge there. -/
theorem pay (c : Column m t) (q : K) (G : Nat → Bool)
    (centerJ : ∀ j : J, c.H (1+j.val) = true ∧ c.H (9+j.val) = true)
    (removed : ∀ e, c.H e = true → G e = false →
       e = 0 ∨ ∃ a b d, m a b = some d ∧ e = path a b d)
    (clean : ∀ j, ¬ (G (exterior t q) = true ∧ G (e₁ t q j) = true ∧
          G (e₂ t q j) = true ∧ G (path j t q) = true))
    (added : G (exterior t q) = true) :
    ∀ j, block c q j = true → m j t = some q := by
  have keep (e : Nat) (lo : 1 ≤ e%8) (hi : e%8 ≤ 4) (old : c.H e = true) :
      G e = true := by
    cases g : G e
    · rcases removed e old g with h | ⟨a,b,d,_,w⟩
      · omega
      · exact False.elim ((special b d a).2 (w ▸ And.intro lo hi))
    · rfl
  intro j hj
  have yes : c.H (path j t q) = true ∧ c.H (e₁ t q j) = true ∧
      c.H (e₂ t q j) = true := by
    have opts : ∀ v : K, v=0 ∨ v=1 ∨ v=2 := by decide +kernel
    rcases opts q with rfl | rfl | rfl <;>
      simpa [block,e₁,e₂,(centerJ j).1,(centerJ j).2] using hj
  obtain ⟨a,b,d,f⟩ := regular t q j
  have omitted : G (path j t q) = false := by
    cases g : G (path j t q)
    · rfl
    · exact False.elim (clean j ⟨added, keep _ a b yes.2.1,keep _ d f yes.2.2,g⟩)
  rcases removed _ yes.1 omitted with zero | ⟨i,u,v,mark,w⟩
  · exact False.elim ((special t q j).1 zero)
  · obtain ⟨rfl,rfl,rfl⟩ := inj _ _ _ _ _ _ w
    exact mark


def nearK (t q u : K) := 8 * (exterior t q / 8) + 5 + u.val
def farK (t q u : K) := 8 * high (exterior t q) + 5 + u.val
def copyK (t q u : K) := exterior t q + 8 * 2^(5+u.val)

def inner (a : Nat) := 0 < a ∧ a / 8 % 32 < 2

private theorem addresses : ∀ t q u : K, u ≠ t →
    inner (nearK t q u) ∧ inner (farK t q u) ∧ inner (copyK t q u) := by
  unfold inner
  decide +kernel

private theorem away : ∀ (j : J) (t q : K), ¬ inner (path j t q) := by
  unfold inner
  decide +kernel

def others (t : K) := ts.filter fun u => u != t
def rest (c : Column m t) (q : K) :=
  total (others t) fun u => (c.H (nearK t q u)).toNat + (c.H (farK t q u)).toNat

theorem lastTwo (c : Column m t) (q : K) (G : Nat → Bool)
    (removed : ∀ e, c.H e = true → G e = false →
       e = 0 ∨ ∃ a b d, m a b = some d ∧ e = path a b d)
    (clean : ∀ u : K, u ≠ t → ¬ (G (exterior t q) = true ∧ G (nearK t q u) = true ∧
          G (farK t q u) = true ∧ G (copyK t q u) = true))
    (added : G (exterior t q) = true)
    (odd : ∀ u : K, u ≠ t → c.H (nearK t q u) = true → c.H (farK t q u) = true →
       c.H (copyK t q u) = true) :
    rest c q ≤ 2 := by
  have keep (e : Nat) (h : inner e) (old : c.H e = true) : G e = true := by
    cases g : G e
    · rcases removed e old g with zero | ⟨a,b,d,_,w⟩
      · have := h.1
        omega
      · exact False.elim (away _ _ _ (w ▸ h))
    · rfl
  have each (u : K) (mem : u ∈ others t) :
      (c.H (nearK t q u)).toNat + (c.H (farK t q u)).toNat ≤ 1 := by
    have ne : u ≠ t := by
      have val := (List.mem_filter.mp mem).2
      simpa using val
    obtain ⟨a,b,d⟩ := addresses t q u ne
    cases x : c.H (nearK t q u) <;> cases y : c.H (farK t q u)
    · decide
    · decide
    · decide
    · exact False.elim (clean u ne ⟨added,keep _ a x,keep _ b y,keep _ d (odd u ne x y)⟩)
  have h := totalLe (others t) _ _ each
  have size : ∀ v : K,(others v).length=2 := by decide +kernel
  rw [Core75.const,size] at h
  exact h


/-- Local physical interface. The degree and parity premises concern only
the listed spokes. The clean premises exclude the six relevant squares.
Normalizing a full graph and deriving its degree bounds are separate steps. -/
theorem physical (c : Column m t) (q : K) (G : Nat → Bool)
    (centerJ : ∀ j : J, c.H (1+j.val) = true ∧ c.H (9+j.val) = true)
    (removed : ∀ e, c.H e = true → G e = false →
       e = 0 ∨ ∃ a b d, m a b = some d ∧ e = path a b d)
    (missing : c.H (exterior t q) = false)
    (added : G (exterior t q) = true)
    (cleanJ : ∀ j, ¬ (G (exterior t q) = true ∧ G (e₁ t q j) = true ∧
          G (e₂ t q j) = true ∧ G (path j t q) = true))
    (cleanK : ∀ u : K, u ≠ t → ¬ (G (exterior t q) = true ∧ G (nearK t q u) = true ∧
          G (farK t q u) = true ∧ G (copyK t q u) = true))
    (oddJ : ∀ j, arm₁ c q j = true → arm₂ c q j = true →
         c.H (path j t q) = true)
    (oddK : ∀ u : K, u ≠ t → c.H (nearK t q u) = true → c.H (farK t q u) = true →
       c.H (copyK t q u) = true)
    (degrees : (if q = 0 then 10 else 11) ≤ centerArms c q + sideArms c q + rest c q) :
    pivot c = false ∧ 4 ≤ price m (exterior t q) := by
  have r := lastTwo c q G removed cleanK added oddK
  have e : Extra c q := ⟨missing, pay c q G centerJ removed cleanJ added,
    lower c q _ r degrees oddJ⟩
  exact ⟨noSpoke c q e, four m t q c e⟩

end NoSpoke88
end

-- phase88/Signed88.lean
section

namespace Signed88
open Core75 Fold75
set_option maxRecDepth 3200
set_option maxHeartbeats 700000

/-- Only the 28 physical square parities at the center are required. -/
def OddAt (g : Graph) (x : Nat) : Prop :=
  ∀ a b : Axis, a ≠ b → even (shape (on g) a b x) = false

private theorem len : axes.length=8 := rfl
private theorem nd : axes.Nodup := by decide +kernel

def score (g : Graph) (x : Nat) (a b : Axis) :=
  equal (on g x a) (on g (step x a) b)
def row (g : Graph) (x : Nat) (a : Axis) := total axes (score g x a)

theorem rowOn (g : Graph) (x : Nat) (a : Axis) (h : on g x a = true) :
    row g x a = deg g (step x a) := by
  unfold row deg
  apply totalCong
  intro b _
  simp [score, equal, h]

theorem rowOff (g : Graph) (x : Nat) (a : Axis) (h : on g x a = false) :
    row g x a + deg g (step x a) = 8 := by
  unfold row deg
  rw [←add]
  have v := totalCong axes (fun b => score g x a b + (on g (step x a) b).toNat)
     (fun _ => 1) (by
       intro b _
       dsimp only [score]
       rw [h]
       cases on g (step x a) b <;> rfl)
  rw [v, const, len]

theorem rowSum (g : Graph) (x : Nat) (odd : OddAt g x) :
    total axes (row g x) = 36 := by
  have v (a b : Axis) :
      score g x a b + score g x b a = 1 + (if b=a then 1 else 0) := by
    by_cases e : b=a
    · subst b
      simp [score, equal, same]
    have u : ∀ p q r t : Bool, even (p,q,r,t)=false →
        equal p t + equal r q = 1 := by decide +kernel
    rw [if_neg e]
    exact u _ _ _ _ (odd a b (Ne.symm e))
  have z (a : Axis) (ha : a∈axes) :
      total axes (score g x a) + total axes (fun b => score g x b a) = 9 := by
    have t := totalCong axes _ _ (fun b _ => v a b)
    simpa only [add, const, len, pick axes nd, if_pos ha] using t
  have t := totalCong axes _ _ z
  rw [add, const, len, swapTotals axes axes (fun a b => score g x b a)] at t
  change total axes (row g x) + total axes (row g x) = 72 at t
  omega

/-- Signed adjacency applied to the degree excess over five. -/
def signedNeighbor (g : Graph) (x : Nat) (a : Axis) : Int :=
  if on g x a then (deg g (step x a) : Int) - 5 else 5 - (deg g (step x a) : Int)

theorem field (g : Graph) (x : Nat) (odd : OddAt g x) :
    (axes.map (signedNeighbor g x)).sum + 2*((deg g x : Int)-5) = 2 := by
  have each (a : Axis) :
      signedNeighbor g x a + 2*(on g x a).toNat + 3 = (row g x a : Int) := by
    cases h : on g x a
    · have k := rowOff g x a h
      simp [signedNeighbor,h]
      omega
    · have k := rowOn g x a h
      simp [signedNeighbor,h]
      omega
  have all (l : List Axis) :
      (l.map (signedNeighbor g x)).sum + 2*(total l (fun a => (on g x a).toNat) : Int)
        + 3*l.length = (total l (row g x) : Int) := by
    induction l with
    | nil => simp [total]
    | cons a l ih =>
      have h := each a
      simp only [total, List.map_cons, List.sum_cons, List.length_cons] at *
      omega
  have h := all axes
  rw [len, rowSum g x odd] at h
  change (axes.map (signedNeighbor g x)).sum + 2*(deg g x : Int) + 3*8 = 36 at h
  omega

def spokes := List.finRange 4
def others := List.finRange 3
def spoke (j : Fin 4) : Axis := ⟨j.val+1, by have := j.isLt; omega⟩
def other (j : Fin 3) : Axis := ⟨j.val+5, by have := j.isLt; omega⟩

private theorem appendSum (a b : List Nat) : (a ++ b).sum = a.sum + b.sum := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem partition (f : Axis → Nat) :
    total axes f = f 0 + total spokes (fun j => f (spoke j)) +
      total others (fun j => f (other j)) := by
  have h : axes = [0] ++ spokes.map spoke ++ others.map other := by decide +kernel
  rw [h]
  simp [total, List.map_map, appendSum, Function.comp_def, Nat.add_assoc]

/-- In the normalized slot the partner is across axis 0. -/
theorem center (g : Graph) (x : Nat) (odd : OddAt g x)
    (partner : on g x 0 = true)
    (selected : ∀ j, on g x (spoke j) = true)
    (sumDeg : total spokes (fun j => deg g (step x (spoke j))) ≤ 19)
    (maxPartner : deg g (step x 0) ≤ 6)
    (maxCenter : deg g x ≤ 6)
    (minOther : ∀ j, 5 ≤ deg g (step x (other j))) :
    deg g x = 6 := by
  by_cases ne : deg g x = 6
  · exact ne
  let f := fun a => (on g x a).toNat
  have b := partition f
  change deg g x = _ at b
  have one : f 0 = 1 := by simp [f, partner]
  have four : total spokes (fun j => f (spoke j)) = 4 := by
    simp [f, selected, const, spokes]
  rw [one, four] at b
  have no : total others (fun j => f (other j)) = 0 := by omega
  have alloff (j : Fin 3) (hj : j∈others) : on g x (other j) = false := by
    have nod : others.Nodup := by decide +kernel
    have h := totalLe others (fun i => if i=j then f (other i) else 0)
       (fun i => f (other i)) (by intro i _; dsimp only; split <;> omega)
    rw [pick others nod, if_pos hj, no] at h
    cases q : on g x (other j)
    · rfl
    · simp [f,q] at h
  have s := partition (row g x)
  rw [rowSum g x odd, rowOn g x 0 partner] at s
  have v := totalCong spokes _ _ (fun j _ => rowOn g x _ (selected j))
  rw [v] at s
  have t := totalLe others (fun j => row g x (other j)) (fun _ => 3) (by
    intro j hj
    have k := rowOff g x _ (alloff j hj)
    have z := minOther j
    dsimp only
    omega)
  rw [const, show others.length=3 from rfl] at t
  omega

theorem both (g : Graph)
    (odd : ∀ x ∈ V, OddAt g x)
    (partner : on g 0 0 = true)
    (selected : ∀ x < 2, ∀ j, on g x (spoke j) = true)
    (sumDeg : ∀ x < 2, total spokes (fun j => deg g (step x (spoke j))) ≤ 19)
    (maxCenter : ∀ x < 2, deg g x ≤ 6)
    (minOther : ∀ x < 2, ∀ j, 5 ≤ deg g (step x (other j))) :
    deg g 0 = 6 ∧ deg g 1 = 6 := by
  have h0 : 0 ∈ V := by simp [V]
  have h1 : 1 ∈ V := by simp [V]
  have z : step 0 0 = 1 := by decide +kernel
  have u : step 1 0 = 0 := by decide +kernel
  have v := same g 0 0
  rw [z, partner] at v
  have a : 0 < 2 := by decide
  have b : 1 < 2 := by decide
  exact ⟨center g 0 (odd 0 h0) partner (selected 0 a) (sumDeg 0 a)
                (by rw [z]; exact maxCenter 1 b) (maxCenter 0 a) (minOther 0 a),
         center g 1 (odd 1 h1) v (selected 1 b) (sumDeg 1 b)
                (by rw [u]; exact maxCenter 0 a) (maxCenter 1 b) (minOther 1 b)⟩

end Signed88
end

-- phase88/Upper88.lean
section
namespace Upper88
open Ring88 Core75 Budget88 Four88
def changes (g h:Graph):Graph:=fun e=>g e && !h e
theorem balance (g h:Graph):
    edgeCount g+edgeCount (changes h g)=edgeCount h+edgeCount (changes g h):=by
  have a(i:Axis)(x:Nat):(on g x i).toNat+(on (changes h g) x i).toNat=
     (on h x i).toNat+(on (changes g h) x i).toNat:=by
    unfold on changes;cases g (addr x i) <;> cases h (addr x i) <;> decide
  unfold edgeCount
  rw [←add,←add]
  apply totalCong
  intro i _
  rw [←add,←add]
  exact totalCong _ _ _ (fun x _=>a i x)
def lateral (m:Board)(es:List Nat):=∀t q:K,exterior t q∈es→
   4≤price m (exterior t q)
theorem one (m:Board)(b:Bool)(p:bounded m b)(es:List Nat)(h:es.Nodup)
    (k:∀e∈es,eligible m b e)(c:lateral m es):es.length≤1:=by
  have lo(e:Nat)(w:e∈es):4≤price m e:=by
    obtain ⟨r,_,y⟩:=List.any_eq_true.mp (reach _ _ _ p (k e w)).1
    obtain ⟨s,_,z⟩:=List.any_eq_true.mp y
    have a:=eq_of_beq z
    rw [←a]at w ⊢
    exact c _ _ w
  have t:=totalLe es _ _ lo
  rw [Core75.const]at t
  have u:=usage m b p es h k
  omega
theorem sharp (g h:Graph)(e:edgeCount h=682)(r:edgeCount (changes h g)≤7)
    (m:Board)(inside outside degree:J→Nat)(missing spare:Nat)
    (needDeg:40≤total rows degree+missing)(limit:missing≤2)
    (arms:∀j,degree j=2+inside j+outside j)
    (inner:total rows inside≤12)(inc:∀j,outside j≤3+used m j)
    (avail:1+total rows (used m)+spare≤edgeCount (changes h g))
    (small:spare=0→∀j,inside j≤3)
    (extra:spare=0→missing=2→∃b, (∀j,8+stock b j≤degree j) ∧
       ∃es:List Nat,es.Nodup ∧ edgeCount (changes g h)≤4+es.length ∧
         lateral m es ∧ ∀u∈es,eligible m b u):
    edgeCount (changes h g)=7 ∧ edgeCount (changes g h)≤5 ∧ edgeCount g≤680:=by
  obtain ⟨a,z,d,_⟩:=radial m inside outside degree missing spare needDeg limit arms inner inc (by omega)
  obtain ⟨b,lo,es,p,t,x,w⟩:=extra z d
  have u:=support m inside outside degree b a arms (small z) inc lo
  have k:=one m b u es p w x
  have q:=balance g h
  omega
end Upper88
end

-- phase88/Witness88.lean
section
namespace Witness88
open Core75 Fold75 Shared78
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
def original:Nat:=3852605478624085757368363006677671243439041838066629328854391032250872661816484501237720981064443506894345949341252924687752197685374820539149913889880313529556433423072991262850468945983894714554929844664467265591218005455317332076405556170432315737966311483536537825134717507118595458584821610253596962203292163394722503152970546267301055657206471102341061942322159817513856823468000718131336195521312375389583267411068478860865088156668150360792118052099120996063536260488391615167269318179698281237691141971601255966206393339693761933161088136996300292666080297251313594583519942091564159101606984365923999
def changed:Nat:=3852605478624085757368363006677671243439041838066629328854391032250872661816484501237720981064443506894345949341252924687752197685374820539149913889880313529556433423072991262850468945983894714554929844664467265591218005455317332076405556170432315737966311483536476652807224660049123426191102404526787826389548722595672307755399626569504963698884684238402903970529843973006983314421456259122981159370662041772693056785382414387893607534367710176121997563639006422231747242531172148287982644567006775006441222363010073926783555659866773025173593810867625586295080463850810133665740559101458311241513230536892062
def H:Graph:=original.testBit
def G:Graph:=changed.testBit
def lost:Graph:=fun x=> H x && !G x
def gained:Graph:=fun x=> G x && !H x
def pattern (m n:Graph):=
   on m 0 0=true ∧ on n 0 0=false ∧
   ∀j:Fin 4,let a:Axis:=⟨1+j.val,by omega⟩
     on m 0 a=true ∧ on m 1 a=true ∧
     on m (2^a.val) 0=false ∧ on n (2^a.val) 0=true
theorem metric:edgeCount H=682 ∧ edgeCount G=680 ∧ edgeCount lost=7 ∧ edgeCount gained=5 ∧
    pattern H G:=by unfold pattern; decide +kernel
def tests (x:Fin 256)(a b:Axis):Bool:=
 if a=b then true else
  !even (shape (on H) a b x.val) &&
  !(on G x.val a && on G x.val b && on G (step x.val a) b && on G (step x.val b) a)
theorem scan:∀a b:Axis,∀x:Fin 256,tests x a b=true:=by decide +kernel
theorem source:allOdd H:=by
  intro x hx a b n
  have t:=scan a b ⟨x,List.mem_range.mp hx⟩
  unfold tests at t
  rw [if_neg n]at t
  have y:(!even (shape (on H) a b x))=true:=(Bool.and_eq_true_iff.mp t).1
  cases k:even (shape (on H) a b x)
  · rfl
  rw [k]at y;contradiction
theorem legal:free G:=by
  intro x hx a b n u
  have t:=scan a b ⟨x,hx⟩
  unfold tests at t
  simp [n,u.1,u.2.1,u.2.2.1,u.2.2.2]at t
theorem attained:∃m n:Graph,allOdd m ∧ free n ∧ edgeCount m=682 ∧ edgeCount n=680 ∧
  edgeCount (fun x=>m x && !n x)=7 ∧ edgeCount (fun x=>n x && !m x)=5 ∧ pattern m n:=
  ⟨H,G,source,legal,metric⟩
end Witness88
end

#print axioms Atlas88.four
#print axioms Atlas88.six
#print axioms Atlas88.checked
#print axioms Atlas88.transfer
#print axioms Atlas88.forbidden
#print axioms Split88.two
#print axioms Seven88.cover
#print axioms Seven88.excluded
#print axioms Seven88.nine
#print axioms Parity88.admissible
#print axioms Path88.obstruction
#print axioms Path88.strict
#print axioms Path88.suffix
#print axioms Tiers88.zero
#print axioms Tiers88.optimal
#print axioms Ring88.plan
#print axioms Ring88.cells
#print axioms Budget88.reach
#print axioms Budget88.usage
#print axioms Four88.radial
#print axioms Four88.support
#print axioms NoSpoke88.physical
#print axioms NoSpoke88.pay
#print axioms NoSpoke88.lower
#print axioms NoSpoke88.noSpoke
#print axioms NoSpoke88.four
#print axioms Signed88.field
#print axioms Signed88.center
#print axioms Signed88.both
#print axioms Upper88.balance
#print axioms Upper88.one
#print axioms Upper88.sharp
#print axioms Witness88.source
#print axioms Witness88.legal
#print axioms Witness88.metric
#print axioms Witness88.attained
