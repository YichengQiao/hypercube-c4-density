import RowsProfile
import BatchCatalogue
namespace Q8Finite
open Q8Certificate Q8Directions Q8RowsProfile Q8ProfileCertificate Q8Batch

/-- A real symmetric, duplicate-free unit-edge adjacency list cannot have profile A
    in any family-matched catalogue entry rejected by the parity certificate. -/
theorem labelled_batch_exclusion (r : Rows) (gr : CubeSubgraph r)
    (n : Nat) (hn : n ∈ ledger) (hr : admitted n = false)
    (hf : FamilyMatch (toggle (unpack 15 n)) (fromRows r)) : descending r ≠ A := by
  intro hp
  exact ledger_excludes n hn hr (fromRows r) hf (from_profile_A r gr hp)

#print axioms labelled_batch_exclusion
#print axioms Q8Directions.counterexample_profile
end Q8Finite
