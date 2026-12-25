module

public import OSR.Rubi.C1.S1_3_1.Stated2
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.3.1: reductions with a polynomial factor -/

namespace OSR.Rubi.S1_3_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule6_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule6.conditions rule6.body rule6.result rule6.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rule6, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, ⟨p', rfl⟩, c4⟩ := hc
  obtain ⟨hf0, H1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3] at c2 c4
  simp only [hdf, hk0, hk1, hk2, hk3, exists_const, true_and, and_true, and_self] at c2 c4
  have hT : (k2 + k3 * x) * (k1 + k3 * x ^ 2) = k3 * I.ext.fn "Px" [x] := by
    rw [hv x]
    linear_combination c4
  have hUV : (k2 + k3 * x) * (k1 + k3 * x ^ 2) ≠ 0 := by
    rw [hT]
    exact mul_ne_zero c2 H1n
  have hU := left_ne_zero_of_mul hUV
  have hV := right_ne_zero_of_mul hUV
  have hZ : I.ext.fn "Px" [x] ^ (p' : ℤ) = (k3 ^ (p' : ℤ))⁻¹ * ((k2 + k3 * x) ^ (p' : ℤ) * (k1 + k3 * x ^ 2) ^ (p' : ℤ)) := by
    rw [← mul_zpow, hT, mul_zpow, inv_mul_cancel_left₀ (zpow_ne_zero _ c2)]
  have p1 := L.int_pow (v := I.ext.fn "Px" [x]) (e := (p' : 𝕜)) (r := (I.ext.fn "Px" [x]) ^ (p')) (p') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢
  have p2 := L.int_pow (v := I.ext.fn "Px" [x]) (e := (p' : 𝕜) + -1) (r := ((I.ext.fn "Px" [x]) ^ (p') * ((I.ext.fn "Px" [x]))⁻¹)) (p' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.int_pow (v := k3) (e := (p' : 𝕜)) (r := (k3) ^ (p')) (p') c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := k2 + k3 * x) (e := (p' : 𝕜)) (r := (k2 + k3 * x) ^ (p')) (p') hU
      (by push_cast; ring) (by simp only [zpow_add₀ hU, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.int_pow (v := k2 + k3 * x) (e := (p' : 𝕜) + -1) (r := ((k2 + k3 * x) ^ (p') * ((k2 + k3 * x))⁻¹)) (p' + (-1)) hU
      (by push_cast; ring) (by simp only [zpow_add₀ hU, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.int_pow (v := k1 + k3 * x ^ 2) (e := (p' : 𝕜)) (r := (k1 + k3 * x ^ 2) ^ (p')) (p') hV
      (by push_cast; ring) (by simp only [zpow_add₀ hV, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.int_pow (v := k1 + k3 * x ^ 2) (e := (p' : 𝕜) + -1) (r := ((k1 + k3 * x ^ 2) ^ (p') * ((k1 + k3 * x ^ 2))⁻¹)) (p' + (-1)) hV
      (by push_cast; ring) (by simp only [zpow_add₀ hV, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (p') H1n
  have z1 := zpow_ne_zero (p') c2
  have z2 := zpow_ne_zero (p') hU
  have z3 := zpow_ne_zero (p') hV
  simp only [hZ, hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, z0, z1, z2, z3, H1, H1n, c1, c2, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (I.ext.fn "Px" [x]) ^ (p') = Z0 at *
  generalize (k3) ^ (p') = Z1 at *
  generalize (k2 + k3 * x) ^ (p') = Z2 at *
  generalize (k1 + k3 * x ^ 2) ^ (p') = Z3 at *
  field_simp

theorem rule6_v2fractional_real : CRule.HoldsFX rule6.heads rule6 .real :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule6_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule6.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule6.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule6.heads]) _ rfl)⟩

theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  ⟨by simp [Supported, rule6.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule6_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule6.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule6.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule6.heads]) _ rfl)⟩

theorem rule9_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule9.conditions rule9.body rule9.result rule9.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule9) rfl (by decide) fun env hc x hF => ?_
  simp only [rule9, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, ⟨p', rfl⟩, c4⟩ := hc
  obtain ⟨hf0, H1⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Px" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0, hk1, hk2, hk3] at c2 c4
  simp only [hdf, hk0, hk1, hk2, hk3, exists_const, true_and, and_true, and_self] at c2 c4
  have hT : (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) *
      (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ 2 =
      4 * (k2 ^ 2 + -1 * 3 * k1 * k3) ^ 3 * I.ext.fn "Px" [x] := by
    rw [hv x]
    linear_combination (-27 * k0 * k3 ^ 2 - 27 * k1 * k3 ^ 2 * x + k2 ^ 3 + 9 * k2 ^ 2 * k3 * x) * c4
  have hUV : (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) * (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ 2 ≠ 0 := by
    rw [hT]
    exact mul_ne_zero (mul_ne_zero (OfNat.ofNat_ne_zero 4) (pow_ne_zero 3 c2)) H1n
  have hU := left_ne_zero_of_mul hUV
  have hV := (pow_ne_zero_iff two_ne_zero).1 (right_ne_zero_of_mul hUV)
  have h4 : (4 : 𝕜) ≠ 0 := OfNat.ofNat_ne_zero 4
  have hW : (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p' : ℤ) * ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p' : ℤ)) ^ 2 = 4 ^ (p' : ℤ) * ((k2 ^ 2 + -1 * 3 * k1 * k3) ^ (p' : ℤ)) ^ 3 * I.ext.fn "Px" [x] ^ (p' : ℤ) := by
    have h := congrArg (fun w => w ^ (p' : ℤ)) hT
    have e : ∀ (w : 𝕜) (n : ℕ), (w ^ n) ^ (p' : ℤ) = (w ^ (p' : ℤ)) ^ n := fun w n => by
      rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
    simpa only [mul_zpow, e] using h
  have hZ : I.ext.fn "Px" [x] ^ (p' : ℤ) = (4 ^ (p' : ℤ) * ((k2 ^ 2 + -1 * 3 * k1 * k3) ^ (p' : ℤ)) ^ 3)⁻¹ * ((k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p' : ℤ) * ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p' : ℤ)) ^ 2) := by
    rw [hW, inv_mul_cancel_left₀ (mul_ne_zero (zpow_ne_zero _ h4) (pow_ne_zero 3 (zpow_ne_zero _ c2)))]
  have p1 := L.int_pow (v := I.ext.fn "Px" [x]) (e := (p' : 𝕜)) (r := (I.ext.fn "Px" [x]) ^ (p')) (p') H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [p1.1, p1.2, and_true, true_and] at ⊢
  have p2 := L.int_pow (v := I.ext.fn "Px" [x]) (e := (p' : 𝕜) + -1) (r := ((I.ext.fn "Px" [x]) ^ (p') * ((I.ext.fn "Px" [x]))⁻¹)) (p' + (-1)) H1n
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.int_pow (v := 4) (e := (p' : 𝕜)) (r := (4) ^ (p')) (p') h4
      (by push_cast; ring) (by simp only [zpow_add₀ h4, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.int_pow (v := k2 ^ 2 + -1 * 3 * k1 * k3) (e := 3 * (p' : 𝕜)) (r := ((k2 ^ 2 + -1 * 3 * k1 * k3) ^ (p')) ^ 3) ((3) * (p')) c2
      (by push_cast; ring) (by simp only [zpow_add₀ c2, zpow_mul' (k2 ^ 2 + -1 * 3 * k1 * k3) (3) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.int_pow (v := k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (e := (p' : 𝕜)) (r := (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p')) (p') hU
      (by push_cast; ring) (by simp only [zpow_add₀ hU, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.int_pow (v := k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (e := (p' : 𝕜) + -1) (r := ((k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p') * ((k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x))⁻¹)) (p' + (-1)) hU
      (by push_cast; ring) (by simp only [zpow_add₀ hU, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p7 := L.int_pow (v := k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (e := 2 * (p' : 𝕜)) (r := ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p')) ^ 2) ((2) * (p')) hV
      (by push_cast; ring) (by simp only [zpow_add₀ hV, zpow_mul' (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (2) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p8 := L.int_pow (v := k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (e := 2 * (p' : 𝕜) + -1) (r := (((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p')) ^ 2 * ((k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x))⁻¹)) ((2) * (p') + (-1)) hV
      (by push_cast; ring) (by simp only [zpow_add₀ hV, zpow_mul' (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) (2) (p'), zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  have z0 := zpow_ne_zero (p') H1n
  have z1 := zpow_ne_zero (p') h4
  have z2 := zpow_ne_zero (p') c2
  have z3 := zpow_ne_zero (p') hU
  have z4 := zpow_ne_zero (p') hV
  simp only [hZ, hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, p4, p5, p6, p7, p8, z0, z1, z2, z3, z4, H1, H1n, c1, c2, c4, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize (I.ext.fn "Px" [x]) ^ (p') = Z0 at *
  generalize (4 : 𝕜) ^ (p') = Z1 at *
  generalize (k2 ^ 2 + -1 * 3 * k1 * k3) ^ (p') = Z2 at *
  generalize (k2 ^ 3 + -1 * 4 * k1 * k2 * k3 + 9 * k0 * k3 ^ 2 + k3 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p') = Z3 at *
  generalize (k1 * k2 + -1 * 9 * k0 * k3 + 2 * (k2 ^ 2 + -1 * 3 * k1 * k3) * x) ^ (p') = Z4 at *
  field_simp

theorem rule9_v2fractional_real : CRule.HoldsFX rule9.heads rule9 .real :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule9_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule9.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule9.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule9.heads]) _ rfl)⟩

theorem rule9_v2fractional_complex : CRule.HoldsFX rule9.heads rule9 .complex :=
  ⟨by simp [Supported, rule9.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule9_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule9.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule9.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule9.heads]) _ rfl)⟩

end OSR.Rubi.S1_3_1
