import Generic
namespace Cover57
open Row353
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
private theorem local353_0_00 : ∀ x0 x1 x2 x3 x4 x5 x8 : Bool,
    ((xor x3 false).toNat + (xor false x5).toNat + (xor x4 false).toNat + (xor false x5).toNat + (xor x4 x3).toNat + (xor x0 x1).toNat + (xor x1 x5).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 false).toNat + (xor x0 x4).toNat + (xor x1 false).toNat + (xor x5 x8).toNat) + 0 ≤ ((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x8).toNat) + 9 := by decide +kernel

private theorem local353_1_00 : ∀ x9 x10 x11 : Bool,
    ((xor false x9).toNat + (xor x10 x9).toNat + (xor false x10).toNat + (xor x11 x9).toNat + (xor false x11).toNat + (xor x11 x10).toNat) + 0 ≤ ((!x9).toNat + (!x10).toNat + (!x11).toNat) + 3 := by decide +kernel

private theorem local353_2_00 : ∀ x12 x13 x14 : Bool,
    ((xor false x12).toNat + (xor x13 x12).toNat + (xor false x13).toNat + (xor x14 x12).toNat + (xor false x14).toNat + (xor x14 x13).toNat) + 0 ≤ ((!x12).toNat + (!x13).toNat + (!x14).toNat) + 3 := by decide +kernel

private theorem local353_0_01 : ∀ x0 x1 x2 x3 x4 x5 x8 : Bool,
    ((xor x3 false).toNat + (xor false x5).toNat + (xor x4 true).toNat + (xor true x5).toNat + (xor x4 x3).toNat + (xor x0 x1).toNat + (xor x1 x5).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 false).toNat + (xor x0 x4).toNat + (xor x1 true).toNat + (xor x5 x8).toNat) + 0 ≤ ((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x8).toNat) + 7 := by decide +kernel

private theorem local353_1_01 : ∀ x9 x10 x11 : Bool,
    ((xor false x9).toNat + (xor x10 x9).toNat + (xor false x10).toNat + (xor x11 x9).toNat + (xor false x11).toNat + (xor x11 x10).toNat) + 0 ≤ ((!x9).toNat + (!x10).toNat + (!x11).toNat) + 3 := by decide +kernel

private theorem local353_2_01 : ∀ x12 x13 x14 : Bool,
    ((xor true x12).toNat + (xor x13 x12).toNat + (xor true x13).toNat + (xor x14 x12).toNat + (xor true x14).toNat + (xor x14 x13).toNat) + 0 ≤ ((!x12).toNat + (!x13).toNat + (!x14).toNat) + 2 := by decide +kernel

private theorem local353_0_10 : ∀ x0 x1 x2 x3 x4 x5 x8 : Bool,
    ((xor x3 true).toNat + (xor true x5).toNat + (xor x4 false).toNat + (xor false x5).toNat + (xor x4 x3).toNat + (xor x0 x1).toNat + (xor x1 x5).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 true).toNat + (xor x0 x4).toNat + (xor x1 false).toNat + (xor x5 x8).toNat) + 0 ≤ ((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x8).toNat) + 7 := by decide +kernel

private theorem local353_1_10 : ∀ x9 x10 x11 : Bool,
    ((xor true x9).toNat + (xor x10 x9).toNat + (xor true x10).toNat + (xor x11 x9).toNat + (xor true x11).toNat + (xor x11 x10).toNat) + 0 ≤ ((!x9).toNat + (!x10).toNat + (!x11).toNat) + 2 := by decide +kernel

private theorem local353_2_10 : ∀ x12 x13 x14 : Bool,
    ((xor false x12).toNat + (xor x13 x12).toNat + (xor false x13).toNat + (xor x14 x12).toNat + (xor false x14).toNat + (xor x14 x13).toNat) + 0 ≤ ((!x12).toNat + (!x13).toNat + (!x14).toNat) + 3 := by decide +kernel

private theorem local353_0_11 : ∀ x0 x1 x2 x3 x4 x5 x8 : Bool,
    ((xor x3 true).toNat + (xor true x5).toNat + (xor x4 true).toNat + (xor true x5).toNat + (xor x4 x3).toNat + (xor x0 x1).toNat + (xor x1 x5).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 true).toNat + (xor x0 x4).toNat + (xor x1 true).toNat + (xor x5 x8).toNat) + 0 ≤ ((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x8).toNat) + 6 := by decide +kernel

private theorem local353_1_11 : ∀ x9 x10 x11 : Bool,
    ((xor true x9).toNat + (xor x10 x9).toNat + (xor true x10).toNat + (xor x11 x9).toNat + (xor true x11).toNat + (xor x11 x10).toNat) + 0 ≤ ((!x9).toNat + (!x10).toNat + (!x11).toNat) + 2 := by decide +kernel

private theorem local353_2_11 : ∀ x12 x13 x14 : Bool,
    ((xor true x12).toNat + (xor x13 x12).toNat + (xor true x13).toNat + (xor x14 x12).toNat + (xor true x14).toNat + (xor x14 x13).toNat) + 0 ≤ ((!x12).toNat + (!x13).toNat + (!x14).toNat) + 2 := by decide +kernel

theorem t353 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    ((xor x3 x6).toNat + (xor x6 x5).toNat + (xor x6 x9).toNat + (xor x4 x7).toNat + (xor x7 x5).toNat + (xor x7 x12).toNat + (xor x4 x3).toNat + (xor x7 x6).toNat + (xor x10 x9).toNat + (xor x13 x12).toNat + (xor x6 x10).toNat + (xor x7 x13).toNat + (xor x0 x1).toNat + (xor x1 x5).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 x6).toNat + (xor x0 x4).toNat + (xor x1 x7).toNat + (xor x5 x8).toNat + (xor x11 x9).toNat + (xor x14 x12).toNat + (xor x6 x11).toNat + (xor x7 x14).toNat + (xor x11 x10).toNat + (xor x14 x13).toNat) + 2*((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x8).toNat + (!x9).toNat + (!x10).toNat + (!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat) ≤ 3*((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x10).toNat + (!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat)+10 := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  cases x6 <;> cases x7
  · have h0 := local353_0_00 x0 x1 x2 x3 x4 x5 x8
    have h1 := local353_1_00 x9 x10 x11
    have h2 := local353_2_00 x12 x13 x14
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local353_0_01 x0 x1 x2 x3 x4 x5 x8
    have h1 := local353_1_01 x9 x10 x11
    have h2 := local353_2_01 x12 x13 x14
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local353_0_10 x0 x1 x2 x3 x4 x5 x8
    have h1 := local353_1_10 x9 x10 x11
    have h2 := local353_2_10 x12 x13 x14
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local353_0_11 x0 x1 x2 x3 x4 x5 x8
    have h1 := local353_1_11 x9 x10 x11
    have h2 := local353_2_11 x12 x13 x14
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega

private theorem local372_0_00 : ∀ x0 x3 x6 x7 x8 x9 x14 : Bool,
    ((xor false x7).toNat + (xor false x3).toNat + (xor false x8).toNat + (xor false x3).toNat + (xor x8 x7).toNat + (xor x6 x9).toNat + (xor x6 x3).toNat + (xor x6 false).toNat + (xor x9 x7).toNat + (xor x6 false).toNat + (xor x9 x8).toNat + (xor x0 x6).toNat + (xor x9 x14).toNat) + 0 ≤ ((!x0).toNat + (!x3).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x14).toNat) + 9 := by decide +kernel

private theorem local372_1_00 : ∀ x1 x10 x11 : Bool,
    ((xor false x1).toNat + (xor false x10).toNat + (xor x1 x10).toNat + (xor false x11).toNat + (xor x1 x11).toNat + (xor x11 x10).toNat) + 0 ≤ ((!x1).toNat + (!x10).toNat + (!x11).toNat) + 3 := by decide +kernel

private theorem local372_2_00 : ∀ x2 x12 x13 : Bool,
    ((xor false x2).toNat + (xor false x12).toNat + (xor x2 x12).toNat + (xor false x13).toNat + (xor x2 x13).toNat + (xor x13 x12).toNat) + 0 ≤ ((!x2).toNat + (!x12).toNat + (!x13).toNat) + 3 := by decide +kernel

private theorem local372_0_01 : ∀ x0 x3 x6 x7 x8 x9 x14 : Bool,
    ((xor false x7).toNat + (xor false x3).toNat + (xor true x8).toNat + (xor true x3).toNat + (xor x8 x7).toNat + (xor x6 x9).toNat + (xor x6 x3).toNat + (xor x6 false).toNat + (xor x9 x7).toNat + (xor x6 true).toNat + (xor x9 x8).toNat + (xor x0 x6).toNat + (xor x9 x14).toNat) + 0 ≤ ((!x0).toNat + (!x3).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x14).toNat) + 7 := by decide +kernel

private theorem local372_1_01 : ∀ x1 x10 x11 : Bool,
    ((xor false x1).toNat + (xor false x10).toNat + (xor x1 x10).toNat + (xor false x11).toNat + (xor x1 x11).toNat + (xor x11 x10).toNat) + 0 ≤ ((!x1).toNat + (!x10).toNat + (!x11).toNat) + 3 := by decide +kernel

private theorem local372_2_01 : ∀ x2 x12 x13 : Bool,
    ((xor true x2).toNat + (xor true x12).toNat + (xor x2 x12).toNat + (xor true x13).toNat + (xor x2 x13).toNat + (xor x13 x12).toNat) + 0 ≤ ((!x2).toNat + (!x12).toNat + (!x13).toNat) + 2 := by decide +kernel

private theorem local372_0_10 : ∀ x0 x3 x6 x7 x8 x9 x14 : Bool,
    ((xor true x7).toNat + (xor true x3).toNat + (xor false x8).toNat + (xor false x3).toNat + (xor x8 x7).toNat + (xor x6 x9).toNat + (xor x6 x3).toNat + (xor x6 true).toNat + (xor x9 x7).toNat + (xor x6 false).toNat + (xor x9 x8).toNat + (xor x0 x6).toNat + (xor x9 x14).toNat) + 0 ≤ ((!x0).toNat + (!x3).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x14).toNat) + 7 := by decide +kernel

private theorem local372_1_10 : ∀ x1 x10 x11 : Bool,
    ((xor true x1).toNat + (xor true x10).toNat + (xor x1 x10).toNat + (xor true x11).toNat + (xor x1 x11).toNat + (xor x11 x10).toNat) + 0 ≤ ((!x1).toNat + (!x10).toNat + (!x11).toNat) + 2 := by decide +kernel

private theorem local372_2_10 : ∀ x2 x12 x13 : Bool,
    ((xor false x2).toNat + (xor false x12).toNat + (xor x2 x12).toNat + (xor false x13).toNat + (xor x2 x13).toNat + (xor x13 x12).toNat) + 0 ≤ ((!x2).toNat + (!x12).toNat + (!x13).toNat) + 3 := by decide +kernel

private theorem local372_0_11 : ∀ x0 x3 x6 x7 x8 x9 x14 : Bool,
    ((xor true x7).toNat + (xor true x3).toNat + (xor true x8).toNat + (xor true x3).toNat + (xor x8 x7).toNat + (xor x6 x9).toNat + (xor x6 x3).toNat + (xor x6 true).toNat + (xor x9 x7).toNat + (xor x6 true).toNat + (xor x9 x8).toNat + (xor x0 x6).toNat + (xor x9 x14).toNat) + 0 ≤ ((!x0).toNat + (!x3).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x14).toNat) + 6 := by decide +kernel

private theorem local372_1_11 : ∀ x1 x10 x11 : Bool,
    ((xor true x1).toNat + (xor true x10).toNat + (xor x1 x10).toNat + (xor true x11).toNat + (xor x1 x11).toNat + (xor x11 x10).toNat) + 0 ≤ ((!x1).toNat + (!x10).toNat + (!x11).toNat) + 2 := by decide +kernel

private theorem local372_2_11 : ∀ x2 x12 x13 : Bool,
    ((xor true x2).toNat + (xor true x12).toNat + (xor x2 x12).toNat + (xor true x13).toNat + (xor x2 x13).toNat + (xor x13 x12).toNat) + 0 ≤ ((!x2).toNat + (!x12).toNat + (!x13).toNat) + 2 := by decide +kernel

theorem t372 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    ((xor x4 x7).toNat + (xor x4 x3).toNat + (xor x5 x8).toNat + (xor x5 x3).toNat + (xor x5 x4).toNat + (xor x8 x7).toNat + (xor x4 x1).toNat + (xor x5 x2).toNat + (xor x4 x10).toNat + (xor x5 x12).toNat + (xor x1 x10).toNat + (xor x2 x12).toNat + (xor x4 x11).toNat + (xor x5 x13).toNat + (xor x1 x11).toNat + (xor x2 x13).toNat + (xor x11 x10).toNat + (xor x13 x12).toNat + (xor x6 x9).toNat + (xor x6 x3).toNat + (xor x6 x4).toNat + (xor x9 x7).toNat + (xor x6 x5).toNat + (xor x9 x8).toNat + (xor x0 x6).toNat + (xor x9 x14).toNat) + 2*((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x10).toNat + (!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat) ≤ 3*((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x10).toNat + (!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat)+10 := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  cases x4 <;> cases x5
  · have h0 := local372_0_00 x0 x3 x6 x7 x8 x9 x14
    have h1 := local372_1_00 x1 x10 x11
    have h2 := local372_2_00 x2 x12 x13
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local372_0_01 x0 x3 x6 x7 x8 x9 x14
    have h1 := local372_1_01 x1 x10 x11
    have h2 := local372_2_01 x2 x12 x13
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local372_0_10 x0 x3 x6 x7 x8 x9 x14
    have h1 := local372_1_10 x1 x10 x11
    have h2 := local372_2_10 x2 x12 x13
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local372_0_11 x0 x3 x6 x7 x8 x9 x14
    have h1 := local372_1_11 x1 x10 x11
    have h2 := local372_2_11 x2 x12 x13
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega

private theorem local373_0_00 : ∀ x0 x1 x2 x3 x4 x7 : Bool,
    ((xor x3 false).toNat + (xor x4 false).toNat + (xor x4 x3).toNat + (xor x7 false).toNat + (xor x7 false).toNat + (xor x0 x1).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 false).toNat + (xor x0 x4).toNat + (xor x1 false).toNat + (xor x1 x7).toNat) + 0 ≤ ((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x7).toNat) + 9 := by decide +kernel

private theorem local373_1_00 : ∀ x8 x9 x10 : Bool,
    ((xor false x8).toNat + (xor x9 x8).toNat + (xor false x9).toNat + (xor x10 x8).toNat + (xor false x10).toNat + (xor x10 x9).toNat) + 0 ≤ ((!x8).toNat + (!x9).toNat + (!x10).toNat) + 3 := by decide +kernel

private theorem local373_2_00 : ∀ x11 x12 x13 x14 : Bool,
    ((xor false x11).toNat + (xor x12 x11).toNat + (xor false x12).toNat + (xor x13 x11).toNat + (xor false x13).toNat + (xor x13 x14).toNat + (xor x13 x12).toNat) + 0 ≤ ((!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat) + 4 := by decide +kernel

private theorem local373_0_01 : ∀ x0 x1 x2 x3 x4 x7 : Bool,
    ((xor x3 false).toNat + (xor x4 true).toNat + (xor x4 x3).toNat + (xor x7 false).toNat + (xor x7 true).toNat + (xor x0 x1).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 false).toNat + (xor x0 x4).toNat + (xor x1 true).toNat + (xor x1 x7).toNat) + 0 ≤ ((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x7).toNat) + 6 := by decide +kernel

private theorem local373_1_01 : ∀ x8 x9 x10 : Bool,
    ((xor false x8).toNat + (xor x9 x8).toNat + (xor false x9).toNat + (xor x10 x8).toNat + (xor false x10).toNat + (xor x10 x9).toNat) + 0 ≤ ((!x8).toNat + (!x9).toNat + (!x10).toNat) + 3 := by decide +kernel

private theorem local373_2_01 : ∀ x11 x12 x13 x14 : Bool,
    ((xor true x11).toNat + (xor x12 x11).toNat + (xor true x12).toNat + (xor x13 x11).toNat + (xor true x13).toNat + (xor x13 x14).toNat + (xor x13 x12).toNat) + 0 ≤ ((!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat) + 3 := by decide +kernel

private theorem local373_0_10 : ∀ x0 x1 x2 x3 x4 x7 : Bool,
    ((xor x3 true).toNat + (xor x4 false).toNat + (xor x4 x3).toNat + (xor x7 true).toNat + (xor x7 false).toNat + (xor x0 x1).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 true).toNat + (xor x0 x4).toNat + (xor x1 false).toNat + (xor x1 x7).toNat) + 0 ≤ ((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x7).toNat) + 6 := by decide +kernel

private theorem local373_1_10 : ∀ x8 x9 x10 : Bool,
    ((xor true x8).toNat + (xor x9 x8).toNat + (xor true x9).toNat + (xor x10 x8).toNat + (xor true x10).toNat + (xor x10 x9).toNat) + 0 ≤ ((!x8).toNat + (!x9).toNat + (!x10).toNat) + 2 := by decide +kernel

private theorem local373_2_10 : ∀ x11 x12 x13 x14 : Bool,
    ((xor false x11).toNat + (xor x12 x11).toNat + (xor false x12).toNat + (xor x13 x11).toNat + (xor false x13).toNat + (xor x13 x14).toNat + (xor x13 x12).toNat) + 0 ≤ ((!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat) + 4 := by decide +kernel

private theorem local373_0_11 : ∀ x0 x1 x2 x3 x4 x7 : Bool,
    ((xor x3 true).toNat + (xor x4 true).toNat + (xor x4 x3).toNat + (xor x7 true).toNat + (xor x7 true).toNat + (xor x0 x1).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 true).toNat + (xor x0 x4).toNat + (xor x1 true).toNat + (xor x1 x7).toNat) + 0 ≤ ((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x7).toNat) + 5 := by decide +kernel

private theorem local373_1_11 : ∀ x8 x9 x10 : Bool,
    ((xor true x8).toNat + (xor x9 x8).toNat + (xor true x9).toNat + (xor x10 x8).toNat + (xor true x10).toNat + (xor x10 x9).toNat) + 0 ≤ ((!x8).toNat + (!x9).toNat + (!x10).toNat) + 2 := by decide +kernel

private theorem local373_2_11 : ∀ x11 x12 x13 x14 : Bool,
    ((xor true x11).toNat + (xor x12 x11).toNat + (xor true x12).toNat + (xor x13 x11).toNat + (xor true x13).toNat + (xor x13 x14).toNat + (xor x13 x12).toNat) + 0 ≤ ((!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat) + 3 := by decide +kernel

theorem t373 : ∀ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 : Bool,
    ((xor x3 x5).toNat + (xor x5 x8).toNat + (xor x4 x6).toNat + (xor x6 x11).toNat + (xor x4 x3).toNat + (xor x6 x5).toNat + (xor x7 x5).toNat + (xor x7 x6).toNat + (xor x9 x8).toNat + (xor x12 x11).toNat + (xor x5 x9).toNat + (xor x6 x12).toNat + (xor x10 x8).toNat + (xor x13 x11).toNat + (xor x5 x10).toNat + (xor x6 x13).toNat + (xor x13 x14).toNat + (xor x10 x9).toNat + (xor x13 x12).toNat + (xor x0 x1).toNat + (xor x0 x2).toNat + (xor x0 x3).toNat + (xor x1 x5).toNat + (xor x0 x4).toNat + (xor x1 x6).toNat + (xor x1 x7).toNat) + 2*((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x10).toNat + (!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat) ≤ 3*((!x0).toNat + (!x1).toNat + (!x2).toNat + (!x3).toNat + (!x4).toNat + (!x5).toNat + (!x6).toNat + (!x7).toNat + (!x8).toNat + (!x9).toNat + (!x10).toNat + (!x11).toNat + (!x12).toNat + (!x13).toNat + (!x14).toNat)+10 := by
  intro x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14
  cases x5 <;> cases x6
  · have h0 := local373_0_00 x0 x1 x2 x3 x4 x7
    have h1 := local373_1_00 x8 x9 x10
    have h2 := local373_2_00 x11 x12 x13 x14
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local373_0_01 x0 x1 x2 x3 x4 x7
    have h1 := local373_1_01 x8 x9 x10
    have h2 := local373_2_01 x11 x12 x13 x14
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local373_0_10 x0 x1 x2 x3 x4 x7
    have h1 := local373_1_10 x8 x9 x10
    have h2 := local373_2_10 x11 x12 x13 x14
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega
  · have h0 := local373_0_11 x0 x1 x2 x3 x4 x7
    have h1 := local373_1_11 x8 x9 x10
    have h2 := local373_2_11 x11 x12 x13 x14
    simp only [Bool.toNat_true,Bool.toNat_false,Bool.not_true,Bool.not_false,Bool.false_xor,Bool.true_xor,Bool.xor_false,Bool.xor_true,Nat.add_zero,Nat.zero_add] at *
    omega

end Cover57
