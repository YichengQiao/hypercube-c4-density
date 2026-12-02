import BatchBase
import BatchCheck00
import BatchCheck01
import BatchCheck02
import BatchCheck03
import BatchCheck04
import BatchCheck05
import BatchCheck06
import BatchCheck07
import BatchCheck08
import BatchCheck09
import BatchCheck10
namespace ShoreBatch57
open Wedge56
set_option maxRecDepth 200000
theorem all_valid : boards.all valid = true := by
  simp only [boards,List.all_cons,List.all_nil,ok_c00,ok_c01,ok_c02,ok_c03,ok_c04,ok_c05,ok_c06,ok_c07,ok_c08,ok_c09,ok_c10,ok_c11,ok_c12,ok_c13,ok_c14,ok_c15,ok_c16,ok_c17,ok_c18,ok_c19,ok_c20,ok_c21,ok_c22,ok_c23,ok_c24,ok_c25,ok_c26,ok_c27,ok_c28,ok_c29,ok_c30,ok_c31,ok_c32,ok_c33,ok_c34,ok_c35,ok_c36,ok_c37,ok_c38,ok_c39,ok_c40,ok_c41,ok_c42,ok_c43,ok_c44,ok_c45,ok_c46,ok_c47,ok_c48,ok_c49,ok_c50,ok_c51,ok_c52,ok_c53,ok_c54,ok_c55,ok_c56,ok_c57,ok_c58,ok_c59,ok_c60,ok_c61,ok_c62,ok_c63,ok_c64,ok_c65,ok_c66,ok_c67,ok_c68,ok_c69,ok_c70,ok_c71,ok_c72,ok_c73,ok_c74,ok_c75,ok_c76,ok_c77,ok_c78,ok_c79,ok_c80,ok_c81,ok_c82,ok_c83,ok_c84,ok_c85,ok_c86,ok_c87,Bool.and_self]
theorem all_upper (s : Bool) (x : Nat) (hx : x<128) (ho : oldPoint x=false)
    (g : Graph) (ha : Agrees s x g) (hf : ∀ q ∈ faces, full g q=0) : countEdges g≤682 :=
  from_tables all_valid s x hx ho g ha hf
#print axioms all_upper
end ShoreBatch57
