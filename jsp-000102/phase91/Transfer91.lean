import Slack86
namespace Transfer91
open Core75 Fold75 Shared78 Degree75 Ledger80 Exchange85 Defect80 Subset85
theorem cancel (g W:Graph)(p:represents g W)(d:scaled g=472)(n:edgeCount W=15):
    totalP (Slack86.canc W)=8*23:=by
  have h:=Slack86.ledger _ _ p
  omega
/-- A class of aligned prefixes, after minimising an energy on that class. -/
def fits (g Q R:Graph):=apart Q R ∧ Star81.nearest g (xorWord g (xorWord Q R))
theorem transfer (g P R:Graph)(family:Graph→Prop)(hit:Graph→Graph→Prop)
   (member:∃Q,family Q)(map:∀Q,family Q→eqPattern P Q ∧ edgeCount Q≤edgeCount P)
   (isolated:∀Q,family Q→fits g Q R→hit Q R)
   (tested:∀Q,family Q→(∀K,family K→hit K R)→¬fits g Q R):
    ¬fits g P R:=by
  intro p
  have same (Q:Graph)(q:family Q):fits g Q R:=by
    obtain ⟨u,v⟩:=map Q q
    exact (Exchange85.replace g P Q R p.2 p.1 u v).2
  obtain ⟨Q,q⟩:=member
  exact tested Q q (fun K h=>isolated K h (same K h)) (same Q q)
#print axioms transfer
#print axioms cancel
end Transfer91
