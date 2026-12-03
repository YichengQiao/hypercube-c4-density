import Merit77
namespace Weight77
open Core75 Fold75 Degree75 Sites75 Bound75 Field76 Sectors76 Merit77
set_option maxRecDepth 6000
set_option maxHeartbeats 1400000

def moment (E:Lab)(k:Axis)(s:Bool):=total (shore k s) (squares E k)
def agreesN (E:Lab)(k:Axis)(s:Bool):=total (shore k s) (matchN E k)
theorem absum (E:Lab)(st:steady E)(k:Axis)(s:Bool):
    4*shoreQ E k s+12*horiz E k s+6*joins E k s+384=moment E k s+2*agreesN E k s:=by
  have p(b:Bool):4*sectorQ E k s b+6*horiz E k s+6*total (part k s b) (fun x=>(E x k).toNat)+192=
      total (part k s b) (squares E k)+2*total (part k s b) (matchN E k):=by
    have w:=totalCong (part k s b) _ _ (fun x _=>tally E k x)
    simp only [←HV E k,add,scale,const,Sectors76.length,size _ _ _ _ st] at w
    unfold sectorQ
    simp only [←HV E k]
    omega
  have a:=p true;have b:=p false
  have t(f:Nat→Nat):total (part k s true) f+total (part k s false) f=total (shore k s) f:=splitPart _ _ true _
  unfold sectorQ at a b
  unfold shoreQ joins moment agreesN
  rw [←t,←t,←t,←t]
  omega

def links (E:Lab)(k:Axis)(x:Nat)(i:Axis):=equal (E x k) (E x i)+equal (E (step x i) k) (E (step x i) i)
theorem msum (E:Lab)(k:Axis)(s:Bool):
    total (part k s false) (fun x=>total (H k) (links E k x))=agreesN E k s:=by
  have w:=transfer k s false (fun x i=>equal (E x k) (E x i))
  unfold agreesN
  rw [←splitPart k s false]
  unfold matchN
  rw [←w]
  unfold links
  simp only [add]
theorem price (E:Lab)(st:steady E)(k:Axis)(s:Bool):
    let F:=fold E k
    24*score E k s+14*agreesN E k s+2*agreesN F k s=
      84*horiz E k s+12*horiz F k s+7168+48*joins E k s:=by
  let F:=fold E k
  have localPay(x:Nat):
       24*row E k x+14*total (H k) (links E k x)+2*total (H k) (links F k x)=
       84*degH E k x+12*degH F k x+112:=by
    have key(i:Axis)(hi:i∈H k):
        24*worth (E x k) (E (step x i) k) (E x i)+14*links E k x i+2*links F k x i=
          84*(E x i).toNat+12*(F x i).toNat+16:=by
      have f:F (step x i) i=F x i:=stay E st k x i
      unfold links
      rw [st x i,f]
      simp only [F,fold,if_neg (HM.mp hi),↓reduceIte]
      cases E x k <;>cases E (step x i) k <;>cases E x i <;>rfl
    have p:=totalCong _ _ _ key
    simp only [add,scale,const,HL] at p
    exact p
  have v:=totalCong (part k s false) _ _ (fun x _=>localPay x)
  simp only [add,scale,msum,const,Sectors76.length] at v
  change 24*score E k s+14*agreesN E k s+2*agreesN F k s=84*horiz E k s+12*horiz F k s+7168+48*joins E k s
  unfold horiz Merit77.score
  omega
theorem weighted (E:Lab)(st:steady E)(k:Axis)(s:Bool):
    let F:=fold E k
    24*score E k s+28*shoreQ E k s+4*shoreQ F k s=
      4096+7*moment E k s+moment F k s:=by
  have a:=absum E st k s;have b:=absum _ (stay E st k) k s
  have z:=price E st k s
  have h:joins (fold E k) k s=joins E k s:=by simp [joins,fold]
  dsimp only at z ⊢
  omega
#print axioms weighted
end Weight77
