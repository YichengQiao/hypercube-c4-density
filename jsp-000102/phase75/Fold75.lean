import Core75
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
