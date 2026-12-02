import BatchBase

namespace ShoreBatch57
open Wedge56
namespace Fast

theorem tables : boards.all valid=true := by native_decide

theorem all_upper (s : Bool) (x : Nat) (hx : x<128) (ho : oldPoint x=false)
    (g : Graph) (ha : Agrees s x g) (hf : ∀q∈faces,full g q=0) : countEdges g≤682 :=
  from_tables tables s x hx ho g ha hf

#print axioms all_upper
end Fast
end ShoreBatch57
