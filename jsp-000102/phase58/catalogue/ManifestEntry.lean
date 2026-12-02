import Batch
namespace Manifest58
inductive Method | supplement | completedParity | row401 | endpoints | corners deriving DecidableEq, BEq
structure Entry where
  index : Nat
  repair : Nat
  method : Method
  deriving DecidableEq, BEq
end Manifest58
