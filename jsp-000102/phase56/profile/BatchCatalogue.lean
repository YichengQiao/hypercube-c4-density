import BatchData00
import BatchData01
import BatchData02
import BatchData03
import BatchData04
import BatchData05
import BatchData06
import BatchData07
import BatchData08
import BatchData09
import BatchData10
import BatchData11
import BatchData12
import BatchData13

namespace Q8Batch
set_option maxRecDepth 60000
set_option maxHeartbeats 2000000
def ledger : List Nat := S00.rows ++ S01.rows ++ S02.rows ++ S03.rows ++ S04.rows ++ S05.rows ++ S06.rows ++ S07.rows ++ S08.rows ++ S09.rows ++ S10.rows ++ S11.rows ++ S12.rows ++ S13.rows
theorem ledgerChecked : summary ledger = (3521,560,true) := by
  unfold ledger
  simp only [appendSummary, S00.rowsChecked, S01.rowsChecked, S02.rowsChecked, S03.rowsChecked, S04.rowsChecked, S05.rowsChecked, S06.rowsChecked, S07.rowsChecked, S08.rowsChecked, S09.rowsChecked, S10.rowsChecked, S11.rowsChecked, S12.rowsChecked, S13.rowsChecked]
  rfl

private theorem summaryFields {xs : List Nat} {l k : Nat} (h : summary xs = (l,k,true)) :
    xs.length=l ∧ xs.countP admitted=k ∧ xs.all validRow=true := by
  exact ⟨congrArg Prod.fst h,congrArg (fun z => z.2.1) h,congrArg (fun z => z.2.2) h⟩

theorem ledger_excludes (n : Nat) (hn : n∈ledger) (hr : admitted n=false)
    (g : Q8PlaneParity.Graph)
    (hm : Q8ProfileCertificate.FamilyMatch (toggle (unpack 15 n)) g) : ¬ Q8PlaneParity.isA g :=
  member_excludes ledger (summaryFields (xs:=ledger) (l:=3521) (k:=560) ledgerChecked).2.2 n hn hr g hm

private theorem complements (xs : List Nat) : xs.countP (fun n => !(admitted n)) +
    xs.countP admitted = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : admitted x <;> simp [List.countP_cons,h] <;> omega

private theorem countFromFields (xs : List Nat) (l k r : Nat)
    (h : summary xs = (l,k,true)) (hk : r+k=l) :
    xs.countP (fun n => !(admitted n))=r := by
  obtain ⟨L,K,_ok⟩ := summaryFields h
  have T := complements xs
  omega

theorem rejected_count : ledger.countP (fun n => !(admitted n))=2961 :=
  countFromFields ledger 3521 560 2961 ledgerChecked (by decide)

#print axioms ledger_excludes
#print axioms rejected_count
end Q8Batch
