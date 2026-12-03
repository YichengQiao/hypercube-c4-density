import Sites80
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
#print axioms five
#print axioms tied
end Tied80
