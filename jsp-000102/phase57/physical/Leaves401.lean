import Score401
import SpinInput

namespace Physical57.Row401
open Wedge56 Target56 SpinFactors
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

theorem leaf000 (g : Graph) : eval Spin401.f000 g = (-3:Int) * (missing t g 1 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f000.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 1)

theorem leaf001 (g : Graph) : eval Spin401.f001 g = (-3:Int) * (missing t g 15 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f001.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 15)

theorem leaf002 (g : Graph) : eval Spin401.f002 g = (-3:Int) * (missing t g 35 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f002.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 35)

theorem leaf003 (g : Graph) : eval Spin401.f003 g = (-3:Int) * (missing t g 65 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f003.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 65)

theorem leaf004 (g : Graph) : eval Spin401.f004 g = (-3:Int) * (missing t g 66 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f004.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 66)

theorem leaf005 (g : Graph) : eval Spin401.f005 g = (-3:Int) * (missing t g 68 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f005.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 68)

theorem leaf006 (g : Graph) : eval Spin401.f006 g = (-3:Int) * (missing t g 71 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f006.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 71)

theorem leaf007 (g : Graph) : eval Spin401.f007 g = (-3:Int) * (missing t g 74 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f007.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 74)

theorem leaf008 (g : Graph) : eval Spin401.f008 g = (-3:Int) * (missing t g 76 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f008.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 76)

theorem leaf009 (g : Graph) : eval Spin401.f009 g = (-3:Int) * (missing t g 79 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f009.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 79)

theorem leaf010 (g : Graph) : eval Spin401.f010 g = (-3:Int) * (missing t g 101 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f010.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 101)

theorem leaf011 (g : Graph) : eval Spin401.f011 g = (-3:Int) * (missing t g 102 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f011.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 102)

theorem leaf012 (g : Graph) : eval Spin401.f012 g = (-3:Int) * (missing t g 1027 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f012.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 1027)

theorem leaf013 (g : Graph) : eval Spin401.f013 g = (-3:Int) * (missing t g 1093 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f013.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 1093)

theorem leaf014 (g : Graph) : eval Spin401.f014 g = (-3:Int) * (missing t g 1094 : Int) := by
  have h : ∀ b0 : Bool, Spin401.f014.values.getD (((b0).toNat) + 2*0) 0 = (-3:Int) * (Int.ofNat (((!b0).toNat))) := by decide +kernel
  exact h (g 1094)

theorem leaf015 (g : Graph) : eval Spin401.f015 g = -(opposite (unionG t g) (7,0,1024,15) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f015.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((b1 && true && !(b0 || b2)) || (b0 && b2 && !(b1 || true))).toNat))) := by decide +kernel
  exact h (g 0) (g 7) (g 1024)

theorem leaf016 (g : Graph) : eval Spin401.f016 g = (-27:Int) * (full g (7,0,1024,15) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f016.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat (((b1 && b0 && b3 && b2).toNat))) := by decide +kernel
  exact h (g 0) (g 7) (g 15) (g 1024)

theorem leaf017 (g : Graph) : eval Spin401.f017 g = (-27:Int) * (bad g (7,0,1024,15) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f017.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 0) (g 7) (g 15) (g 1024)

theorem leaf018 (g : Graph) : eval Spin401.f018 g = (-27:Int) * (full g (2,1,33,18) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f018.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat (((b1 && b0 && b3 && b2).toNat))) := by decide +kernel
  exact h (g 1) (g 2) (g 18) (g 33)

theorem leaf019 (g : Graph) : eval Spin401.f019 g = (-27:Int) * (bad g (2,1,33,18) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f019.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 1) (g 2) (g 18) (g 33)

theorem leaf020 (g : Graph) : eval Spin401.f020 g = (full (unionG t g) (3,1,65,19) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f020.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b0 && true && true && b1).toNat))) := by decide +kernel
  exact h (g 3) (g 19)

theorem leaf021 (g : Graph) : eval Spin401.f021 g = (-27:Int) * (bad g (3,1,65,19) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f021.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 1) (g 3) (g 19) (g 65)

theorem leaf022 (g : Graph) : eval Spin401.f022 g = (full (unionG t g) (3,2,66,35) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f022.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b1 && b0 && true && true).toNat))) := by decide +kernel
  exact h (g 2) (g 3)

theorem leaf023 (g : Graph) : eval Spin401.f023 g = (-27:Int) * (bad g (3,2,66,35) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f023.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 2) (g 3) (g 35) (g 66)

theorem leaf024 (g : Graph) : eval Spin401.f024 g = (full (unionG t g) (7,3,1027,71) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f024.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b1 && b0 && true && true).toNat))) := by decide +kernel
  exact h (g 3) (g 7)

theorem leaf025 (g : Graph) : eval Spin401.f025 g = (-27:Int) * (bad g (7,3,1027,71) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f025.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 3) (g 7) (g 71) (g 1027)

theorem leaf026 (g : Graph) : eval Spin401.f026 g = (full (unionG t g) (15,11,1035,79) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f026.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && b0 && b1 && true).toNat))) := by decide +kernel
  exact h (g 11) (g 1035)

theorem leaf027 (g : Graph) : eval Spin401.f027 g = -(opposite (unionG t g) (15,11,1035,79) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f027.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = -(Int.ofNat ((((true && true && !(b0 || b1)) || (b0 && b1 && !(true || true))).toNat))) := by decide +kernel
  exact h (g 11) (g 1035)

theorem leaf028 (g : Graph) : eval Spin401.f028 g = -(opposite (unionG t g) (35,33,97,51) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f028.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((true && b1 && !(b0 || b2)) || (b0 && b2 && !(true || b1))).toNat))) := by decide +kernel
  exact h (g 33) (g 51) (g 97)

theorem leaf029 (g : Graph) : eval Spin401.f029 g = (-27:Int) * (bad g (35,33,97,51) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f029.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 33) (g 35) (g 51) (g 97)

theorem leaf030 (g : Graph) : eval Spin401.f030 g = (full (unionG t g) (37,35,291,101) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f030.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b0 && true && b1 && true).toNat))) := by decide +kernel
  exact h (g 37) (g 291)

theorem leaf031 (g : Graph) : eval Spin401.f031 g = (-27:Int) * (bad g (37,35,291,101) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f031.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 35) (g 37) (g 101) (g 291)

theorem leaf032 (g : Graph) : eval Spin401.f032 g = (full (unionG t g) (38,35,547,102) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f032.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b0 && true && b1 && true).toNat))) := by decide +kernel
  exact h (g 38) (g 547)

theorem leaf033 (g : Graph) : eval Spin401.f033 g = (-27:Int) * (bad g (38,35,547,102) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f033.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 35) (g 38) (g 102) (g 547)

theorem leaf034 (g : Graph) : eval Spin401.f034 g = (full (unionG t g) (66,64,96,74) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f034.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && b0 && b1 && true).toNat))) := by decide +kernel
  exact h (g 64) (g 96)

theorem leaf035 (g : Graph) : eval Spin401.f035 g = -(opposite (unionG t g) (66,64,96,74) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f035.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = -(Int.ofNat ((((true && true && !(b0 || b1)) || (b0 && b1 && !(true || true))).toNat))) := by decide +kernel
  exact h (g 64) (g 96)

theorem leaf036 (g : Graph) : eval Spin401.f036 g = (-27:Int) * (bad g (66,64,96,74) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f036.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 64) (g 66) (g 74) (g 96)

theorem leaf037 (g : Graph) : eval Spin401.f037 g = (full (unionG t g) (68,64,192,76) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f037.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && b0 && b1 && true).toNat))) := by decide +kernel
  exact h (g 64) (g 192)

theorem leaf038 (g : Graph) : eval Spin401.f038 g = (-27:Int) * (bad g (68,64,192,76) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f038.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 64) (g 68) (g 76) (g 192)

theorem leaf039 (g : Graph) : eval Spin401.f039 g = (full (unionG t g) (71,64,1088,79) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f039.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && b0 && b1 && true).toNat))) := by decide +kernel
  exact h (g 64) (g 1088)

theorem leaf040 (g : Graph) : eval Spin401.f040 g = -(opposite (unionG t g) (71,64,1088,79) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f040.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = -(Int.ofNat ((((true && true && !(b0 || b1)) || (b0 && b1 && !(true || true))).toNat))) := by decide +kernel
  exact h (g 64) (g 1088)

theorem leaf041 (g : Graph) : eval Spin401.f041 g = (-27:Int) * (bad g (71,64,1088,79) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f041.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 64) (g 71) (g 79) (g 1088)

theorem leaf042 (g : Graph) : eval Spin401.f042 g = (full (unionG t g) (66,65,97,82) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f042.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 82) (g 97)

theorem leaf043 (g : Graph) : eval Spin401.f043 g = (-27:Int) * (bad g (66,65,97,82) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f043.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 65) (g 66) (g 82) (g 97)

theorem leaf044 (g : Graph) : eval Spin401.f044 g = (full (unionG t g) (68,65,193,84) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f044.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 84) (g 193)

theorem leaf045 (g : Graph) : eval Spin401.f045 g = (-27:Int) * (bad g (68,65,193,84) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f045.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 65) (g 68) (g 84) (g 193)

theorem leaf046 (g : Graph) : eval Spin401.f046 g = (full (unionG t g) (71,65,1089,87) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f046.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 87) (g 1089)

theorem leaf047 (g : Graph) : eval Spin401.f047 g = (-27:Int) * (bad g (71,65,1089,87) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f047.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 65) (g 71) (g 87) (g 1089)

theorem leaf048 (g : Graph) : eval Spin401.f048 g = (full (unionG t g) (68,66,194,100) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f048.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 100) (g 194)

theorem leaf049 (g : Graph) : eval Spin401.f049 g = (-27:Int) * (bad g (68,66,194,100) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f049.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 66) (g 68) (g 100) (g 194)

theorem leaf050 (g : Graph) : eval Spin401.f050 g = (full (unionG t g) (69,66,322,101) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f050.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b0 && true && b1 && true).toNat))) := by decide +kernel
  exact h (g 69) (g 322)

theorem leaf051 (g : Graph) : eval Spin401.f051 g = (-27:Int) * (bad g (69,66,322,101) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f051.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 66) (g 69) (g 101) (g 322)

theorem leaf052 (g : Graph) : eval Spin401.f052 g = (full (unionG t g) (70,66,578,102) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f052.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b0 && true && b1 && true).toNat))) := by decide +kernel
  exact h (g 70) (g 578)

theorem leaf053 (g : Graph) : eval Spin401.f053 g = (-27:Int) * (bad g (70,66,578,102) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f053.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 66) (g 70) (g 102) (g 578)

theorem leaf054 (g : Graph) : eval Spin401.f054 g = (full (unionG t g) (71,66,1090,103) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f054.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 103) (g 1090)

theorem leaf055 (g : Graph) : eval Spin401.f055 g = (-27:Int) * (bad g (71,66,1090,103) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f055.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 66) (g 71) (g 103) (g 1090)

theorem leaf056 (g : Graph) : eval Spin401.f056 g = (full (unionG t g) (71,68,1092,199) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f056.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 199) (g 1092)

theorem leaf057 (g : Graph) : eval Spin401.f057 g = (-27:Int) * (bad g (71,68,1092,199) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f057.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 68) (g 71) (g 199) (g 1092)

theorem leaf058 (g : Graph) : eval Spin401.f058 g = (full (unionG t g) (71,69,1093,327) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f058.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && b0 && true && b1).toNat))) := by decide +kernel
  exact h (g 69) (g 327)

theorem leaf059 (g : Graph) : eval Spin401.f059 g = (-27:Int) * (bad g (71,69,1093,327) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f059.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 69) (g 71) (g 327) (g 1093)

theorem leaf060 (g : Graph) : eval Spin401.f060 g = (full (unionG t g) (71,70,1094,583) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f060.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && b0 && true && b1).toNat))) := by decide +kernel
  exact h (g 70) (g 583)

theorem leaf061 (g : Graph) : eval Spin401.f061 g = (-27:Int) * (bad g (71,70,1094,583) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f061.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 70) (g 71) (g 583) (g 1094)

theorem leaf062 (g : Graph) : eval Spin401.f062 g = (full (unionG t g) (76,74,202,108) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f062.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 108) (g 202)

theorem leaf063 (g : Graph) : eval Spin401.f063 g = (-27:Int) * (bad g (76,74,202,108) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f063.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 74) (g 76) (g 108) (g 202)

theorem leaf064 (g : Graph) : eval Spin401.f064 g = -(opposite (unionG t g) (77,74,330,109) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f064.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((b0 && b1 && !(true || b2)) || (true && b2 && !(b0 || b1))).toNat))) := by decide +kernel
  exact h (g 77) (g 109) (g 330)

theorem leaf065 (g : Graph) : eval Spin401.f065 g = (-27:Int) * (bad g (77,74,330,109) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f065.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 74) (g 77) (g 109) (g 330)

theorem leaf066 (g : Graph) : eval Spin401.f066 g = -(opposite (unionG t g) (78,74,586,110) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f066.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((b0 && b1 && !(true || b2)) || (true && b2 && !(b0 || b1))).toNat))) := by decide +kernel
  exact h (g 78) (g 110) (g 586)

theorem leaf067 (g : Graph) : eval Spin401.f067 g = (-27:Int) * (bad g (78,74,586,110) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f067.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 74) (g 78) (g 110) (g 586)

theorem leaf068 (g : Graph) : eval Spin401.f068 g = (full (unionG t g) (79,74,1098,111) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f068.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 111) (g 1098)

theorem leaf069 (g : Graph) : eval Spin401.f069 g = (-27:Int) * (bad g (79,74,1098,111) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f069.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 74) (g 79) (g 111) (g 1098)

theorem leaf070 (g : Graph) : eval Spin401.f070 g = (full (unionG t g) (79,76,1100,207) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f070.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 207) (g 1100)

theorem leaf071 (g : Graph) : eval Spin401.f071 g = (-27:Int) * (bad g (79,76,1100,207) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f071.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 76) (g 79) (g 207) (g 1100)

theorem leaf072 (g : Graph) : eval Spin401.f072 g = -(opposite (unionG t g) (79,77,1101,335) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f072.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((true && b1 && !(b0 || b2)) || (b0 && b2 && !(true || b1))).toNat))) := by decide +kernel
  exact h (g 77) (g 335) (g 1101)

theorem leaf073 (g : Graph) : eval Spin401.f073 g = (-27:Int) * (bad g (79,77,1101,335) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f073.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 77) (g 79) (g 335) (g 1101)

theorem leaf074 (g : Graph) : eval Spin401.f074 g = -(opposite (unionG t g) (79,78,1102,591) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f074.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((true && b1 && !(b0 || b2)) || (b0 && b2 && !(true || b1))).toNat))) := by decide +kernel
  exact h (g 78) (g 591) (g 1102)

theorem leaf075 (g : Graph) : eval Spin401.f075 g = (-27:Int) * (bad g (79,78,1102,591) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f075.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 78) (g 79) (g 591) (g 1102)

theorem leaf076 (g : Graph) : eval Spin401.f076 g = -(opposite (unionG t g) (101,96,352,109) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f076.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((true && b1 && !(b0 || b2)) || (b0 && b2 && !(true || b1))).toNat))) := by decide +kernel
  exact h (g 96) (g 109) (g 352)

theorem leaf077 (g : Graph) : eval Spin401.f077 g = (-27:Int) * (bad g (101,96,352,109) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f077.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 96) (g 101) (g 109) (g 352)

theorem leaf078 (g : Graph) : eval Spin401.f078 g = -(opposite (unionG t g) (102,96,608,110) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f078.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((true && b1 && !(b0 || b2)) || (b0 && b2 && !(true || b1))).toNat))) := by decide +kernel
  exact h (g 96) (g 110) (g 608)

theorem leaf079 (g : Graph) : eval Spin401.f079 g = (-27:Int) * (bad g (102,96,608,110) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f079.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 96) (g 102) (g 110) (g 608)

theorem leaf080 (g : Graph) : eval Spin401.f080 g = (full (unionG t g) (102,101,613,358) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f080.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 358) (g 613)

theorem leaf081 (g : Graph) : eval Spin401.f081 g = (-27:Int) * (bad g (102,101,613,358) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f081.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 101) (g 102) (g 358) (g 613)

theorem leaf082 (g : Graph) : eval Spin401.f082 g = -(opposite (unionG t g) (1027,1024,1088,1035) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f082.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((true && b1 && !(b0 || b2)) || (b0 && b2 && !(true || b1))).toNat))) := by decide +kernel
  exact h (g 1024) (g 1035) (g 1088)

theorem leaf083 (g : Graph) : eval Spin401.f083 g = (-27:Int) * (full g (1027,1024,1088,1035) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f083.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat (((b1 && b0 && b3 && b2).toNat))) := by decide +kernel
  exact h (g 1024) (g 1027) (g 1035) (g 1088)

theorem leaf084 (g : Graph) : eval Spin401.f084 g = (-27:Int) * (bad g (1027,1024,1088,1035) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f084.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 1024) (g 1027) (g 1035) (g 1088)

theorem leaf085 (g : Graph) : eval Spin401.f085 g = (full (unionG t g) (1029,1027,1283,1093) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f085.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b0 && true && b1 && true).toNat))) := by decide +kernel
  exact h (g 1029) (g 1283)

theorem leaf086 (g : Graph) : eval Spin401.f086 g = (-27:Int) * (bad g (1029,1027,1283,1093) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f086.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 1027) (g 1029) (g 1093) (g 1283)

theorem leaf087 (g : Graph) : eval Spin401.f087 g = (full (unionG t g) (1030,1027,1539,1094) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f087.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((b0 && true && b1 && true).toNat))) := by decide +kernel
  exact h (g 1030) (g 1539)

theorem leaf088 (g : Graph) : eval Spin401.f088 g = (-27:Int) * (bad g (1030,1027,1539,1094) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f088.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 1027) (g 1030) (g 1094) (g 1539)

theorem leaf089 (g : Graph) : eval Spin401.f089 g = -(opposite (unionG t g) (1093,1088,1344,1101) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f089.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((true && b1 && !(b0 || b2)) || (b0 && b2 && !(true || b1))).toNat))) := by decide +kernel
  exact h (g 1088) (g 1101) (g 1344)

theorem leaf090 (g : Graph) : eval Spin401.f090 g = (-27:Int) * (bad g (1093,1088,1344,1101) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f090.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 1088) (g 1093) (g 1101) (g 1344)

theorem leaf091 (g : Graph) : eval Spin401.f091 g = -(opposite (unionG t g) (1094,1088,1600,1102) : Int) := by
  have h : ∀ b0 b1 b2 : Bool, Spin401.f091.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*0))) 0 = -(Int.ofNat ((((true && b1 && !(b0 || b2)) || (b0 && b2 && !(true || b1))).toNat))) := by decide +kernel
  exact h (g 1088) (g 1102) (g 1600)

theorem leaf092 (g : Graph) : eval Spin401.f092 g = (-27:Int) * (bad g (1094,1088,1600,1102) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f092.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == true).toNat))) := by decide +kernel
  exact h (g 1088) (g 1094) (g 1102) (g 1600)

theorem leaf093 (g : Graph) : eval Spin401.f093 g = (full (unionG t g) (1094,1093,1605,1350) : Int) := by
  have h : ∀ b0 b1 : Bool, Spin401.f093.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*0)) 0 = (Int.ofNat (((true && true && b1 && b0).toNat))) := by decide +kernel
  exact h (g 1350) (g 1605)

theorem leaf094 (g : Graph) : eval Spin401.f094 g = (-27:Int) * (bad g (1094,1093,1605,1350) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f094.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = (-27:Int) * (Int.ofNat ((((xor (xor b1 b0) (xor b3 b2)) == false).toNat))) := by decide +kernel
  exact h (g 1093) (g 1094) (g 1350) (g 1605)

theorem leaf095 (g : Graph) : eval Spin401.f095 g = -(high (degree (unionG t g) 8) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f095.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = -(Int.ofNat (high (((b1).toNat) + (((true).toNat) + (((true).toNat) + (((b0).toNat) + (((true).toNat) + (((b2).toNat) + (((b3).toNat) + (((true).toNat) + 0)))))))))) := by decide +kernel
  exact h (g 3) (g 64) (g 69) (g 70)

theorem leaf096 (g : Graph) : eval Spin401.f096 g = -(high (degree (unionG t g) 9) : Int) := by
  have h : ∀ b0 b1 b2 b3 b4 : Bool, Spin401.f096.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*(((b4).toNat) + 2*0))))) 0 = -(Int.ofNat (high (((b1).toNat) + (((b2).toNat) + (((true).toNat) + (((b0).toNat) + (((true).toNat) + (((b3).toNat) + (((b4).toNat) + (((true).toNat) + 0)))))))))) := by decide +kernel
  exact h (g 11) (g 64) (g 73) (g 77) (g 78)

theorem leaf097 (g : Graph) : eval Spin401.f097 g = -(high (degree (unionG t g) 12) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f097.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = -(Int.ofNat (high (((b0).toNat) + (((b1).toNat) + (((true).toNat) + (((true).toNat) + (((b2).toNat) + (((true).toNat) + (((true).toNat) + (((b3).toNat) + 0)))))))))) := by decide +kernel
  exact h (g 96) (g 97) (g 100) (g 103)

theorem leaf098 (g : Graph) : eval Spin401.f098 g = -(high (degree (unionG t g) 136) : Int) := by
  have h : ∀ b0 b1 b2 b3 : Bool, Spin401.f098.values.getD (((b0).toNat) + 2*(((b1).toNat) + 2*(((b2).toNat) + 2*(((b3).toNat) + 2*0)))) 0 = -(Int.ofNat (high (((b0).toNat) + (((b1).toNat) + (((b2).toNat) + (((true).toNat) + (((b3).toNat) + (((true).toNat) + (((true).toNat) + (((true).toNat) + 0)))))))))) := by decide +kernel
  exact h (g 1088) (g 1089) (g 1090) (g 1092)

end Physical57.Row401
