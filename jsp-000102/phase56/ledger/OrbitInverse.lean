import Orbit
namespace Row353.Orbit
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000
private def backAx (i : Nat) := [1,3,4,6,7,5,2,0][i]?.getD 8
private def high (f : Face) := max (backAx (f.1%8)) (backAx (f.2.1%8))
private def low (f : Face) := min (backAx (f.1%8)) (backAx (f.2.1%8))
private def backV (x : Nat) := (0xbfbdb7b5afada7a5fffdf7f5efede7e53f3d37352f2d27257f7d77756f6d67659f9d97958f8d8785dfddd7d5cfcdc7c51f1d17150f0d07055f5d57554f4d4745bbb9b3b1aba9a3a1fbf9f3f1ebe9e3e13b3933312b2923217b7973716b6963619b9993918b898381dbd9d3d1cbc9c3c11b1913110b0903015b5953514b494341bebcb6b4aeaca6a4fefcf6f4eeece6e43e3c36342e2c26247e7c76746e6c66649e9c96948e8c8684dedcd6d4ceccc6c41e1c16140e0c06045e5c56544e4c4644bab8b2b0aaa8a2a0faf8f2f0eae8e2e03a3832302a2822207a7872706a6862609a9892908a888280dad8d2d0cac8c2c01a1812100a0802005a5852504a484240 >>> (8*x)) &&& 255
private def point (f : Face) := backV (f.1/8) &&& (255-2^(high f)-2^(low f))
private def original (f : Face) := makeFace (high f) (low f) (point f)

private theorem reverseTable : faces.all (fun f => decide (high f < 8 ∧ low f < high f ∧
    point f < 256 ∧ ((point f).testBit (high f) || (point f).testBit (low f))=false ∧
    imFace (original f) = f))=true := by decide +kernel

theorem canonical_iff (g : Graph) : canonicalSyndrome g ↔ hasSyndrome (pull edgeImage g) := by
  refine ⟨canonicalPull g,?_⟩
  intro hs f hf
  have h := of_decide_eq_true ((List.all_eq_true.mp reverseTable) f hf)
  have hp : original f ∈ faces := face_of_xyz _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2.1
  have bit := hs (original f) hp
  have aligned := beq_iff_eq.mp ((List.all_eq_true.mp canonicalImage) (original f) hp)
  rw [image_odd g _ hp,h.2.2.2.2] at bit
  rw [h.2.2.2.2] at aligned
  exact bit.trans aligned

#print axioms canonical_iff
end Row353.Orbit

