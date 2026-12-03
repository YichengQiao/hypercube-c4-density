import Std

namespace Capacity66
set_option maxHeartbeats 8000000
set_option maxRecDepth 150000

-- BEGIN DATA
def m0 : List Nat := [6, 11, 23, 29, 41, 58, 64, 98, 128, 139, 145, 150, 167, 187, 191, 215, 226, 234, 240, 260, 303, 308, 352, 360, 372, 426, 428, 458, 472, 480, 495, 502, 509, 540, 551, 563, 570, 605, 656, 673, 710, 736, 781, 784, 801, 812, 826]
def rest0 : List Nat := [2, 10, 13, 16, 24, 25, 28, 35, 40, 42, 46, 48, 49, 56, 57, 66, 74, 76, 82, 85, 90, 91, 92, 95, 97, 99, 100, 106, 108, 115, 120, 121, 123, 126]
def m1 : List Nat := [3, 8, 28, 46, 67, 82, 89, 104, 110, 112, 126, 146, 152, 164, 174, 182, 209, 224, 244, 249, 252, 272, 286, 289, 298, 326, 337, 365, 415, 433, 449, 456, 487, 494, 513, 529, 565, 568, 670, 672, 695, 711, 742, 756, 800, 807, 815]
def rest1 : List Nat := [2, 7, 10, 13, 28, 30, 39, 49, 55, 56, 57, 60, 68, 71, 72, 74, 76, 79, 82, 87, 89, 90, 92, 94, 100, 105, 110, 111, 113, 120, 121, 122, 123, 126]
def m2 : List Nat := [5, 19, 24, 31, 53, 57, 69, 111, 121, 131, 141, 176, 204, 256, 262, 279, 280, 294, 309, 333, 342, 363, 374, 381, 412, 450, 460, 484, 508, 518, 543, 550, 562, 569, 576, 614, 649, 674, 690, 696, 718, 729, 737, 793, 849, 863]
def rest2 : List Nat := [1, 5, 6, 13, 14, 16, 19, 24, 26, 28, 30, 33, 35, 38, 49, 55, 56, 57, 59, 60, 66, 67, 70, 76, 83, 89, 90, 91, 95, 101, 108, 110, 111, 116, 120, 126]
def other : List Nat := [13, 14, 33, 34, 52, 60, 61, 65, 83, 92, 95, 122, 124, 157, 166, 195, 196, 222, 228, 238, 248, 265, 291, 293, 312, 314, 344, 359, 367, 393, 406, 440, 451, 488, 520, 527, 532, 533, 572, 579, 588, 593, 602, 616, 617, 618, 701, 717, 724, 730, 732, 753, 764, 787, 842, 869, 882]
def lower : Nat := 0x41020810205100440b083030b20401032044b161064c033844c0f40050234001107402442308b172c20c190328d4a3470c193070b170f01061418904243012450a9830543a0401538856a438122d133954555c1821238994165d025463d197643c184961c057b36716296b3897978
def upper : Nat := 0x4003080430600241091830609200490120143163060c1a1860317408112008942075024121509572e40c0933681523340c5d1a1845d2e81021400916106002250b991614a21448530946b51b146551b116c1740861418887142d12346a88b572dc145932c182b37b0c646b19e6b69
def sample : Nat := 0xb02529c001526823c4381a2528c28318
-- END DATA

def lo (e : Nat) : Nat := e/7
def hi (e : Nat) : Nat := e/7 + 2^(e%7)
def common : List Nat :=
  (List.range (7*128)).filter (fun e => !(lo e).testBit (e%7) && lower.testBit e && upper.testBit e)
def ends : List Nat → List Nat
  | [] => []
  | e::es => lo e :: hi e :: ends es
def miss (cover : Nat → Bool) (e : Nat) := !(cover (lo e)) && !(cover (hi e))

private theorem charge (es : List Nat) (cover : Nat → Bool) :
    es.length ≤ (es.filter (miss cover)).length + ((ends es).filter cover).length := by
  induction es with
  | nil => simp [ends]
  | cons e es ih =>
    cases ha:cover (lo e) <;> cases hb:cover (hi e) <;>
      simp_all [ends,miss,List.filter_cons] <;> omega

private theorem matching_charge (es rest : List Nat)
    (hp : (ends es ++ rest).Perm (List.range 128)) (cover : Nat → Bool) :
    es.length ≤ (es.filter (miss cover)).length + ((List.range 128).filter cover).length := by
  have eq := (hp.filter cover).length_eq
  rw [List.filter_append, List.length_append] at eq
  have h := charge es cover
  omega

private theorem order0 : (ends m0 ++ rest0).Perm (List.range 128) := by decide +kernel
private theorem order1 : (ends m1 ++ rest1).Perm (List.range 128) := by decide +kernel
private theorem order2 : (ends m2 ++ rest2).Perm (List.range 128) := by decide +kernel
private theorem edgeOrder : (m0 ++ m1 ++ m2 ++ other).Perm common := by decide +kernel
private theorem size : m0.length + m1.length + m2.length = 140 := by decide

theorem uncovered_eleven (cover : Nat → Bool) (small : ((List.range 128).filter cover).length ≤ 43) :
    11 ≤ (common.filter (miss cover)).length := by
  have a := matching_charge m0 rest0 order0 cover
  have b := matching_charge m1 rest1 order1 cover
  have c := matching_charge m2 rest2 order2 cover
  have total := (edgeOrder.filter (miss cover)).length_eq
  simp only [List.filter_append, List.length_append] at total
  have t := size
  omega

theorem attained : ((List.range 128).filter sample.testBit).length = 43 ∧
    (common.filter (miss sample.testBit)).length = 11 ∧ common.length = 197 := by decide +kernel

#print axioms Capacity66.uncovered_eleven
#print axioms Capacity66.attained
end Capacity66
