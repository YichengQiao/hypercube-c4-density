import Std
namespace Outside76
set_option maxRecDepth 24000
set_option maxHeartbeats 1200000

abbrev Graph := Nat → Bool
abbrev Event := Nat × Int
def amount (g:Graph) (s:Event) : Int := if g s.1 then 0 else s.2
def bill (g:Graph) (es:List Event) := (es.map (amount g)).sum
theorem shuffle (g:Graph) {x y:List Event} (p:x.Perm y) : bill g x=bill g y:=by
  induction p with
  | nil=>rfl
  | cons _ _ ih=>simp [bill] at *; omega
  | swap=>simp [bill];omega
  | trans _ _ a b=>exact a.trans b
def excess (h:Event) : List Event → Int
  | []=>max 0 h.2
  | t::l=>if h.1=t.1 then excess (h.1,h.2+t.2) l else max 0 h.2+excess t l
theorem step (g:Graph) (h:Event) : amount g h≤max 0 h.2:=by
  unfold amount;split <;>omega
theorem pay (g:Graph) (h:Event) (l:List Event) : amount g h+bill g l≤excess h l:=by
  induction l generalizing h with
  | nil =>simpa [bill,excess] using step g h
  | cons t l ih =>
    change amount g h+(amount g t+bill g l)≤_
    rw [excess]
    split
    next he=>
      have hh:=ih (h.1,h.2+t.2)
      have sum:amount g h+amount g t=amount g (h.1,h.2+t.2):=by
        unfold amount;rw [he];split <;>simp_all
      omega
    next=>have a:=ih t;have b:=step g h;omega
def cmp (a b:Event):Bool:=decide (a.1≤b.1)
def over (l:List Event):=excess (0,0) (l.mergeSort cmp)
theorem cover (g:Graph) (l:List Event):bill g l≤over l:=by
  have h:=pay g (0,0) (l.mergeSort cmp)
  rw [shuffle g (List.mergeSort_perm l cmp)] at h
  simpa [over,amount] using h
def edges:List Nat:=(List.range 8).flatMap fun i=>(List.range 256).filterMap fun x=>
  if x.testBit i then none else some (8*x+i)
def count (g:Graph) (es:List Nat):= (es.filter g).length
def maskAt (m x:Nat):=decide (x<2048) && !(x/8).testBit (x%8) && m.testBit (x%8)
def agrees (g u:Graph) (m:Nat):=∀ x, maskAt m x=true→g x=u x
def regular (x a b:Nat):Bool:=decide (x<256 ∧ a<b ∧ b<8) && !(x.testBit a || x.testBit b)
def square (x a b:Nat):List Nat:=[8*x+a,8*x+b,8*(x+2^a)+b,8*(x+2^b)+a]
def free (g:Graph):=∀ x a b, regular x a b=true→∃ e∈square x a b,g e=false
def dx (f:Nat):=f%256
def da (f:Nat):=f/256%8
def db (f:Nat):=f/2048%8
def weight (f:Nat):Int:= ↑(f/16384 : Nat)
def checks (u:Graph)(m f:Nat):Bool:=regular (dx f) (da f) (db f) &&
  (square (dx f) (da f) (db f)).all (fun e=> !maskAt m e || u e)
def debit (m f:Nat):List Event:=
  ((square (dx f) (da f) (db f)).filter fun e=> !maskAt m e).map fun e=>(e,weight f)
def budget (u:Graph) (m:Nat) (l:List Nat):List Event:=
  l.map fun e=>(e,if maskAt m e && !u e then 0 else -100000)
def candidates (u:Graph)(m:Nat)(l:List Nat):=count (fun e=> !maskAt m e || u e) l

theorem money (u g:Graph) (m:Nat)(h:agrees g u m)(l:List Nat):
    bill g (budget u m l)=100000*((count g l:Int)-(candidates u m l:Int)):=by
  induction l with
  | nil=>simp [count,candidates,bill,budget]
  | cons a l ih=>
    change amount g (a,if maskAt m a && !u a then 0 else -100000)+ bill g (budget u m l)=_
    rw [ih]
    have e:=h a
    cases ha:maskAt m a <;> cases hb:u a <;> cases hc:g a <;>
      simp [ha,hb,hc,amount,count,candidates] at * <;>omega

def fees (w:Int)(l:List Nat):List Event:=l.map fun e=>(e,w)
theorem nn (g:Graph)(w:Int)(h:0≤w)(l:List Nat):0≤bill g (fees w l):=by
  induction l with
  | nil=>simp [fees,bill]
  | cons x l ih=>
    change 0≤amount g (x,w)+bill g (fees w l)
    simp only [amount];split <;>omega
theorem hit (g:Graph)(w:Int)(h:0≤w)(l:List Nat)(e:Nat)(he:e∈l)(off:g e=false):
    w≤bill g (fees w l):=by
  induction l with
  | nil=>simp at he
  | cons a l ih=>
    change w≤amount g (a,w)+bill g (fees w l)
    simp only [List.mem_cons] at he
    cases he with
    | inl t=>subst a;have p:=nn g w h l;simp [amount,off];omega
    | inr t=>have p:=ih t;simp only [amount];split <;>omega
theorem row (u g:Graph) (m:Nat)(h:agrees g u m)(legal:free g)(f:Nat)
    (good:checks u m f=true):weight f≤bill g (debit m f):=by
  unfold checks at good
  rw [Bool.and_eq_true] at good
  obtain ⟨e,he,ho⟩:= legal _ _ _ good.1
  have ht:=List.all_eq_true.mp good.2 e he
  have hm:maskAt m e=false:=by
    cases hd:maskAt m e
    · rfl
    · have hu:=h e hd;simp [hd,←hu,ho] at ht
  apply hit g (weight f) (by unfold weight;omega) _ e _ ho
  simp [he,hm]
theorem both (g:Graph)(u v:List Event):bill g (u++v)=bill g u+bill g v:=by
  induction u with
  | nil=>simp [bill]
  | cons a u ih=>simp [bill] at *;omega
theorem sumrows (u g:Graph) (m:Nat)(h:agrees g u m)(legal:free g)(fs:List Nat)
    (good:fs.all (checks u m)=true):
    (fs.map weight).sum≤bill g (fs.flatMap (debit m)):=by
  induction fs with
  | nil=>simp [bill]
  | cons f l ih=>
    simp only [List.all_cons,Bool.and_eq_true] at good
    have t:=row u g m h legal f good.1
    have s:=ih good.2
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,both]
    omega

def events (u:Graph)(m:Nat)(fs:List Nat):=budget u m edges++fs.flatMap (debit m)
def valid (u:Graph)(m bound:Nat)(fs:List Nat):Bool:=
  fs.all (checks u m) && decide (over (events u m fs) + 100000*(candidates u m edges:Int)
    < 100000*((bound:Int)+1)+(fs.map weight).sum)
theorem upper (u g:Graph) (m:Nat)(h:agrees g u m)(legal:free g)(fs:List Nat)
    (b:Nat)(ok:valid u m b fs=true):count g edges≤b:=by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  have p:=cover g (events u m fs)
  have q:=sumrows u g m h legal fs ok.1
  unfold events at p ok
  rw [both,money u g m h edges] at p
  omega
#print axioms upper

def bank : Array (List Nat) :=
  (((include_str "prices.txt").splitOn "\n").map fun s=>
    (s.trim.splitOn " ").map fun t=>t.toNat?.getD 0).toArray
def entry (m:Nat):=bank[m+1]?.getD []
def seed:Graph:=((bank[0]?.getD []).headD 0).testBit
def top (m:Nat):=(entry m).headD 0
def witness (m:Nat):Graph:=((entry m).drop 1 |>.headD 0).testBit
def prices (m:Nat):=(entry m).drop 2
def boards:List Nat:=(List.range 256).filter fun m=>decide (2≤count m.testBit (List.range 8))

def okFree (g:Graph):Bool:=(List.range 8).all fun b=>(List.range b).all fun a=>
  (List.range 256).all fun x=> !regular x a b || (square x a b).any (!g ·)
theorem isFree (g:Graph)(p:okFree g=true):free g:=by
  intro x a b h
  have sizes:=h
  simp only [regular,Bool.and_eq_true,decide_eq_true_eq] at sizes
  have b1:=List.all_eq_true.mp p b (List.mem_range.mpr sizes.1.2.2)
  have a1:=List.all_eq_true.mp b1 a (List.mem_range.mpr sizes.1.2.1)
  have x1:=List.all_eq_true.mp a1 x (List.mem_range.mpr sizes.1.1)
  simpa [h,List.any_eq_true] using x1

def okMatch (g u:Graph)(m:Nat):Bool:=
  (List.range 2048).all fun e=> !maskAt m e || decide (g e=u e)
theorem isMatch (g u:Graph)(m:Nat)(p:okMatch g u m=true):agrees g u m:=by
  intro e h
  have sizes:=h
  simp only [maskAt,Bool.and_eq_true,decide_eq_true_eq] at sizes
  have a:=List.all_eq_true.mp p e (List.mem_range.mpr sizes.1.1)
  simpa [h] using a

def test (m:Nat):Bool:=valid seed m (top m) (prices m) &&
  okFree (witness m) && okMatch (witness m) seed m &&
  decide (count (witness m) edges=top m ∧ top m≤682 ∧ (top m=682↔m=136))

theorem allBoards:boards.all test=true:=by native_decide
theorem exactMax (m:Nat)(low:m<256)(pins:2≤count m.testBit (List.range 8)):
    (∀ g,free g→agrees g seed m→count g edges≤top m) ∧
    free (witness m) ∧ agrees (witness m) seed m ∧ count (witness m) edges=top m ∧
    top m≤682 ∧ (top m=682↔m=136):=by
  have inside:m∈boards:=by simp [boards,low,pins]
  have r:=List.all_eq_true.mp allBoards m inside
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at r
  exact ⟨fun g f h=>upper seed g m h f _ _ r.1.1.1,
        isFree _ r.1.1.2,isMatch _ _ _ r.1.2,r.2⟩
#print axioms exactMax
end Outside76
