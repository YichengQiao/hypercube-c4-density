import Sectors76
namespace Merit77
open Core75 Fold75 Degree75 Sites75 Bound75 Field76 Sectors76
set_option maxRecDepth 5500
set_option maxHeartbeats 1200000

def worth (u v h:Bool):Nat:=if u && v then (if h then 3 else 1) else (if h then 4 else 0)
def row (E:Lab)(k:Axis)(x:Nat):=total (H k) (fun i=>worth (E x k) (E (step x i) k) (E x i))
def score (E:Lab)(k:Axis)(s:Bool):=2*joins E k s+total (part k s false) (row E k)
theorem both (E:Lab)(st:steady E)(k:Axis)(s:Bool):
    2*score E k s=4*joins E k s+total (shore k s) (row E k):=by
  have z:=transfer k s true (fun x i=>worth (E x k) (E (step x i) k) (E x i))
  have sym(x:Nat)(i:Axis):worth (E (step x i) k) (E (step (step x i) i) k) (E (step x i) i)=
      worth (E x k) (E (step x i) k) (E x i):=by rw [twice,st];simp only [worth,Bool.and_comm]
  simp only [sym] at z
  change total (part k s true) (row E k)=total (part k s false) (row E k) at z
  have t:=splitPart k s true (row E k)
  change _+total (part k s false) _=_ at t
  unfold score
  omega

theorem cover (g:Graph)(sq:free g)(k:Axis):
    4*edgeCount g≤score (on g) k false+score (on g) k true:=by
  let E:=on g
  have point(x:Nat)(hx:x∈V):4*degH E k x+4*degH E k (step x k)≤row E k x+row E k (step x k):=by
    have atom(i:Axis)(hi:i∈H k):4*(E x i).toNat+4*(E (step x k) i).toNat≤
        worth (E x k) (E (step x i) k) (E x i)+
        worth (E (step x k) k) (E (step (step x k) i) k) (E (step x k) i):=by
      have a:∀u v b c:Bool,solid (u,v,b,c)=0 →
          4*b.toNat+4*c.toNat ≤worth u v b+worth u v c:=by decide +kernel
      simp only [E,commute x k i,same]
      exact a _ _ _ _ (noSolid g sq k i (Ne.symm (HM.mp hi)) x hx)
    have p:=totalLe _ _ _ atom
    simp only [add,scale] at p
    exact p
  have t:=totalLe _ _ _ point
  simp only [add,scale,repeatSum] at t
  have v:=totalCong V _ _ (fun x _=>HV E k x)
  rw [add] at v
  have handshake:total V (atV E)=2*edgeCount g:=(countV E).symm.trans (countG g)
  have a:=both E (same g) k true
  have b:=both E (same g) k false
  have c:=splitShore k true (row E k)
  have d:=splitShore k true (fun x=>(E x k).toNat)
  change _+total (shore k false) _=_ at c
  change joins E k true+joins E k false=_ at d
  change 4*edgeCount g≤score E k false+score E k true
  omega

theorem necessary (g:Graph)(sq:free g)(big:683≤edgeCount g)(k:Axis):
    ∃s,1366≤score (on g) k s:=by
  have h:=cover g sq k
  by_cases z:1366≤score (on g) k false
  · exact ⟨false,z⟩
  exact ⟨true,by omega⟩
#print axioms necessary
end Merit77
