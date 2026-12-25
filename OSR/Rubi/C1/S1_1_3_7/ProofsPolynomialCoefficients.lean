module

public import OSR.Rubi.C1.S1_1_3_7.Stated2
public import OSR.Rubi.C1.S1_1_3_7.Stated3
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Data.String.Basic
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.CubeRootSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.PolynomialConstantTerm
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.3.7: more reductions with a polynomial -/

namespace OSR.Rubi.S1_1_3_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule14_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule14) rfl (by decide) fun env hc x hF => ?_
  simp only [rule14, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3 c4 c5
  simp only [hdf, hk0, hk1, hk2, exists_const, true_and, and_true, and_self] at c3 c4 c5
  obtain rfl : k0 = k1 ^ 2 / k2 := by
    field_simp
    linear_combination -c4
  obtain rfl : a = -b * k1 ^ 3 / k2 ^ 3 := by
    field_simp
    linear_combination c5
  have n1 : k1 + -1 * k2 * x ≠ 0 := fun h => V1 (by
    field_simp
    linear_combination (-b * (k1 ^ 2 + k1 * k2 * x + k2 ^ 2 * x ^ 2)) * h)
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, c2, c3, V1, hf0, n1, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  have n2 : k1 ^ 2 + k1 * k2 * x + k2 ^ 2 * x ^ 2 ≠ 0 := fun h => V1 (by
    field_simp
    linear_combination (-b * (k1 + -1 * k2 * x)) * h)
  have e : -b * k1 ^ 3 / k2 ^ 3 + b * x ^ 3 = -b * ((k1 + -1 * k2 * x) * (k1 ^ 2 + k1 * k2 * x + k2 ^ 2 * x ^ 2)) / k2 ^ 3 := by
    field_simp
    ring
  rw [e]
  have n3 : k1 * (k1 + k2 * x) + k2 ^ 2 * x ^ 2 ≠ 0 := fun h => n2 (by linear_combination h)
  field_simp

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule14_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule14.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule14.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule14.heads]) _ rfl)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule14_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule14.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule14.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule14.heads]) _ rfl)⟩

theorem rule15_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule15.conditions rule15.body rule15.result rule15.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule15) rfl (by decide) fun env hc x hF => ?_
  simp only [rule15, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_iff, two_thirds_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined a (1 * 3⁻¹) := by tauto
  have hw : P.powDefined b (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined a (2 * 3⁻¹) := by tauto
  have hw2 : P.powDefined b (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.cube hu
  obtain ⟨v3, v0⟩ := LP.cube hw
  rw [(LP.cube_root_sq hu2).2, (LP.cube_root_sq hw2).2] at c3
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, hw, u0, v0, c2, V1, hf0, one_third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow a (1 * 3⁻¹) = U at *
  generalize P.pow b (1 * 3⁻¹) = V at *
  clear hu hw hu2 hw2
  obtain ⟨q, rfl⟩ : ∃ q, U = q * V := ⟨U / V, by field_simp⟩
  obtain rfl : a = (q * V) ^ 3 := by linear_combination -u3
  obtain rfl : b = V ^ 3 := by linear_combination -v3
  obtain rfl : k0 = q * k1 + 2 * q ^ 2 * k2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    linear_combination c3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (V ^ 3 * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (V ^ 3 * (q + x)) * h)
  have e : (q * V) ^ 3 + V ^ 3 * x ^ 3 = V ^ 3 * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [mul_inv_cancel_right₀ v0, e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule15_v2fractional_real : CRule.HoldsFX rule15.heads rule15 .real :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule15_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule15.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule15.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule15.heads]) _ rfl)⟩

theorem rule15_v2fractional_complex : CRule.HoldsFX rule15.heads rule15 .complex :=
  ⟨by simp [Supported, rule15.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule15_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule15.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule15.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule15.heads]) _ rfl)⟩

theorem rule16_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule16.conditions rule16.body rule16.result rule16.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule16) rfl (by decide) fun env hc x hF => ?_
  simp only [rule16, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_iff, two_thirds_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (-1 * a) (1 * 3⁻¹) := by tauto
  have hw : P.powDefined (-1 * b) (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined (-1 * a) (2 * 3⁻¹) := by tauto
  have hw2 : P.powDefined (-1 * b) (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.cube hu
  obtain ⟨v3, v0⟩ := LP.cube hw
  rw [(LP.cube_root_sq hu2).2, (LP.cube_root_sq hw2).2] at c3
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, hw, u0, v0, c2, V1, hf0, one_third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a) (1 * 3⁻¹) = U at *
  generalize P.pow (-1 * b) (1 * 3⁻¹) = V at *
  clear hu hw hu2 hw2
  obtain ⟨q, rfl⟩ : ∃ q, U = q * V := ⟨U / V, by field_simp⟩
  obtain rfl : a = -(q * V) ^ 3 := by linear_combination u3
  obtain rfl : b = -V ^ 3 := by linear_combination v3
  obtain rfl : k0 = q * k1 + 2 * q ^ 2 * k2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    linear_combination c3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (-V ^ 3 * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (-V ^ 3 * (q + x)) * h)
  have e : -(q * V) ^ 3 + -V ^ 3 * x ^ 3 = -V ^ 3 * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [mul_inv_cancel_right₀ v0, e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule16_v2fractional_real : CRule.HoldsFX rule16.heads rule16 .real :=
  ⟨by simp [Supported, rule16.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule16_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule16.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule16.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule16.heads]) _ rfl)⟩

theorem rule16_v2fractional_complex : CRule.HoldsFX rule16.heads rule16 .complex :=
  ⟨by simp [Supported, rule16.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule16_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule16.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule16.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule16.heads]) _ rfl)⟩

theorem rule17_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule17.conditions rule17.body rule17.result rule17.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule17) rfl (by decide) fun env hc x hF => ?_
  simp only [rule17, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_iff, two_thirds_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (-1 * a) (1 * 3⁻¹) := by tauto
  have hw : P.powDefined b (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined (-1 * a) (2 * 3⁻¹) := by tauto
  have hw2 : P.powDefined b (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.cube hu
  obtain ⟨v3, v0⟩ := LP.cube hw
  rw [(LP.cube_root_sq hu2).2, (LP.cube_root_sq hw2).2] at c3
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, hw, u0, v0, c2, V1, hf0, one_third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a) (1 * 3⁻¹) = U at *
  generalize P.pow b (1 * 3⁻¹) = V at *
  clear hu hw hu2 hw2
  obtain ⟨q, rfl⟩ : ∃ q, U = q * V := ⟨U / V, by field_simp⟩
  obtain rfl : a = -(q * V) ^ 3 := by linear_combination u3
  obtain rfl : b = V ^ 3 := by linear_combination -v3
  obtain rfl : k0 = -q * k1 + 2 * q ^ 2 * k2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    linear_combination c3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (V ^ 3 * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (V ^ 3 * (x - q)) * h)
  have e : -(q * V) ^ 3 + V ^ 3 * x ^ 3 = V ^ 3 * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [mul_inv_cancel_right₀ v0, e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule17_v2fractional_real : CRule.HoldsFX rule17.heads rule17 .real :=
  ⟨by simp [Supported, rule17.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule17_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule17.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule17.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule17.heads]) _ rfl)⟩

theorem rule17_v2fractional_complex : CRule.HoldsFX rule17.heads rule17 .complex :=
  ⟨by simp [Supported, rule17.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule17_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule17.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule17.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule17.heads]) _ rfl)⟩

theorem rule18_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule18.conditions rule18.body rule18.result rule18.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule18) rfl (by decide) fun env hc x hF => ?_
  simp only [rule18, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_iff, two_thirds_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined a (1 * 3⁻¹) := by tauto
  have hw : P.powDefined (-1 * b) (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined a (2 * 3⁻¹) := by tauto
  have hw2 : P.powDefined (-1 * b) (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.cube hu
  obtain ⟨v3, v0⟩ := LP.cube hw
  rw [(LP.cube_root_sq hu2).2, (LP.cube_root_sq hw2).2] at c3
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, hw, u0, v0, c2, V1, hf0, one_third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow a (1 * 3⁻¹) = U at *
  generalize P.pow (-1 * b) (1 * 3⁻¹) = V at *
  clear hu hw hu2 hw2
  obtain ⟨q, rfl⟩ : ∃ q, U = q * V := ⟨U / V, by field_simp⟩
  obtain rfl : a = (q * V) ^ 3 := by linear_combination -u3
  obtain rfl : b = -V ^ 3 := by linear_combination v3
  obtain rfl : k0 = -q * k1 + 2 * q ^ 2 * k2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 v0)
    linear_combination c3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (-V ^ 3 * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (-V ^ 3 * (x - q)) * h)
  have e : (q * V) ^ 3 + -V ^ 3 * x ^ 3 = -V ^ 3 * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [mul_inv_cancel_right₀ v0, e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule18_v2fractional_real : CRule.HoldsFX rule18.heads rule18 .real :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule18_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule18.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule18.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule18.heads]) _ rfl)⟩

theorem rule18_v2fractional_complex : CRule.HoldsFX rule18.heads rule18 .complex :=
  ⟨by simp [Supported, rule18.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule18_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule18.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule18.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule18.heads]) _ rfl)⟩

theorem rule19_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule19.conditions rule19.body rule19.result rule19.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule19) rfl (by decide) fun env hc x hF => ?_
  simp only [rule19, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_iff, two_thirds_iff, third_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (a * b⁻¹) (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined (a * b⁻¹) (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  rw [(LP.cube_root_sq hu2).2] at c3
  obtain ⟨u3, u0⟩ := LP.cube hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c2, V1, hf0, one_third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = q ^ 3 * b := by
    field_simp at u3
    linear_combination -u3
  obtain rfl : k0 = q * k1 + 2 * q ^ 2 * k2 := by linear_combination c3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (q + x)) * h)
  have e : q ^ 3 * b + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule19_v2fractional_real : CRule.HoldsFX rule19.heads rule19 .real :=
  ⟨by simp [Supported, rule19.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule19_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule19.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule19.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule19.heads]) _ rfl)⟩

theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  ⟨by simp [Supported, rule19.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule19_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule19.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule19.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule19.heads]) _ rfl)⟩

theorem rule20_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule20.conditions rule20.body rule20.result rule20.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule20) rfl (by decide) fun env hc x hF => ?_
  simp only [rule20, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_iff, two_thirds_iff, third_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (a * b⁻¹) 3⁻¹ := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.cube_inv hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c2, V1, hf0, third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * b⁻¹) 3⁻¹ = q at *
  obtain rfl : a = q ^ 3 * b := by
    field_simp at u3
    linear_combination -u3
  obtain rfl : k0 = q * k1 + 2 * q ^ 2 * k2 := by linear_combination c3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (q + x)) * h)
  have e : q ^ 3 * b + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule20_v2fractional_real : CRule.HoldsFX rule20.heads rule20 .real :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule20_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule20.heads]) _ rfl)⟩

theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  ⟨by simp [Supported, rule20.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule20_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule20.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule20.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule20.heads]) _ rfl)⟩

theorem rule21_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule21.conditions rule21.body rule21.result rule21.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule21) rfl (by decide) fun env hc x hF => ?_
  simp only [rule21, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_iff, two_thirds_iff, third_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (-1 * a * b⁻¹) (1 * 3⁻¹) := by tauto
  have hu2 : P.powDefined (-1 * a * b⁻¹) (2 * 3⁻¹) := by tauto
  obtain ⟨-, c3⟩ := c3
  rw [(LP.cube_root_sq hu2).2] at c3
  obtain ⟨u3, u0⟩ := LP.cube hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c2, V1, hf0, one_third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = -q ^ 3 * b := by
    field_simp at u3
    linear_combination u3
  obtain rfl : k0 = -q * k1 + 2 * q ^ 2 * k2 := by linear_combination c3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (x - q)) * h)
  have e : -q ^ 3 * b + b * x ^ 3 = b * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule21_v2fractional_real : CRule.HoldsFX rule21.heads rule21 .real :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule21_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule21.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule21.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule21.heads]) _ rfl)⟩

theorem rule21_v2fractional_complex : CRule.HoldsFX rule21.heads rule21 .complex :=
  ⟨by simp [Supported, rule21.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule21_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule21.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule21.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule21.heads]) _ rfl)⟩

theorem rule22_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule22.conditions rule22.body rule22.result rule22.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule22) rfl (by decide) fun env hc x hF => ?_
  simp only [rule22, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2] at c3
  simp only [hdf, hk0, hk1, hk2, exists_const, one_third_iff, two_thirds_iff, third_iff, true_and, and_true, and_self] at c3
  have hu : P.powDefined (-1 * a * b⁻¹) 3⁻¹ := by tauto
  obtain ⟨-, c3⟩ := c3
  obtain ⟨u3, u0⟩ := LP.cube_inv hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c2, V1, hf0, third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a * b⁻¹) 3⁻¹ = q at *
  obtain rfl : a = -q ^ 3 * b := by
    field_simp at u3
    linear_combination u3
  obtain rfl : k0 = -q * k1 + 2 * q ^ 2 * k2 := by linear_combination c3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (x - q)) * h)
  have e : -q ^ 3 * b + b * x ^ 3 = b * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule22_v2fractional_real : CRule.HoldsFX rule22.heads rule22 .real :=
  ⟨by simp [Supported, rule22.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule22_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule22.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule22.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule22.heads]) _ rfl)⟩

theorem rule22_v2fractional_complex : CRule.HoldsFX rule22.heads rule22 .complex :=
  ⟨by simp [Supported, rule22.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule22_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule22.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule22.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule22.heads]) _ rfl)⟩

theorem rule23_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule23.conditions rule23.body rule23.result rule23.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule23) rfl (by decide) fun env hc x hF => ?_
  simp only [rule23, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  simp only [hk0, hk1, hk2, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hk0, hk1, hk2, L.pow.pow_two, V1, c1, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize eT0 : a + b * x ^ 3 = Y0 at *
  field_simp

theorem rule23_v2fractional_real : CRule.HoldsFX rule23.heads rule23 .real :=
  ⟨by simp [Supported, rule23.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule23_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule23.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule23.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule23.heads]) _ rfl)⟩

theorem rule23_v2fractional_complex : CRule.HoldsFX rule23.heads rule23 .complex :=
  ⟨by simp [Supported, rule23.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule23_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule23.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule23.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule23.heads]) _ rfl)⟩

theorem rule26_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule26.conditions rule26.body rule26.result rule26.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule26) rfl (by decide) fun env hc x hF => ?_
  simp only [rule26, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  obtain ⟨r2, z0⟩ := L.root_of_pos _ c2.2
  have hu : P.powDefined (a * b⁻¹) (1 * 3⁻¹) := L.root_pow _ _ r2 z0
  obtain ⟨u3, u0⟩ := LP.cube hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c4, c3, V1, hf0, one_third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = q ^ 3 * b := by
    field_simp at u3
    linear_combination -u3
  have n1 : q + x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + -1 * q * x + x ^ 2)) * h)
  have n2 : q ^ 2 + -1 * q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (q + x)) * h)
  have e : q ^ 3 * b + b * x ^ 3 = b * ((q + x) * (q ^ 2 + -1 * q * x + x ^ 2)) := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n2 ⊢
  generalize hN : -(q * x) + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule26_v2fractional_real : CRule.HoldsFX rule26.heads rule26 .real :=
  ⟨by simp [Supported, rule26.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule26_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule26.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule26.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule26.heads]) _ rfl)⟩

theorem rule26_v2fractional_complex : CRule.HoldsFX rule26.heads rule26 .complex :=
  ⟨by simp [Supported, rule26.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule26_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule26.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule26.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule26.heads]) _ rfl)⟩

theorem rule27_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule27.conditions rule27.body rule27.result rule27.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule27) rfl (by decide) fun env hc x hF => ?_
  simp only [rule27, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4⟩ := hc
  obtain ⟨hf0, V1⟩ := hF
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P2" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, hk0, hk1, hk2, hv⟩ := coefficients_two LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hv
  obtain ⟨r2, z0⟩ := L.root_of_pos _ c2.2
  have hu : P.powDefined (-1 * a * b⁻¹) (1 * 3⁻¹) := L.root_pow _ _ r2 z0
  obtain ⟨u3, u0⟩ := LP.cube hu
  simp only [hk0, hk1, hk2]
  simp only [hv x, hdf, hk0, hk1, hk2, hu, c4, c3, V1, hf0, one_third_iff, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (-1 * a * b⁻¹) (1 * 3⁻¹) = q at *
  obtain rfl : a = -q ^ 3 * b := by
    field_simp at u3
    linear_combination u3
  have n1 : q + -1 * x ≠ 0 := fun h => V1 (by linear_combination (b * (q ^ 2 + q * x + x ^ 2) * -1) * h)
  have n2 : q ^ 2 + q * x + x ^ 2 ≠ 0 := fun h => V1 (by linear_combination (b * (x - q)) * h)
  have e : -q ^ 3 * b + b * x ^ 3 = b * ((q + -1 * x) * (q ^ 2 + q * x + x ^ 2)) * -1 := by ring
  simp only [e]
  refine ⟨⟨n1, n2⟩, ?_⟩
  simp only [mul_inv, mul_inv_rev]
  ring_nf at n1 n2 ⊢
  generalize hN : q * x + q ^ 2 + x ^ 2 = N at *
  field_simp
  subst hN
  ring

theorem rule27_v2fractional_real : CRule.HoldsFX rule27.heads rule27 .real :=
  ⟨by simp [Supported, rule27.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule27_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule27.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule27.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule27.heads]) _ rfl)⟩

theorem rule27_v2fractional_complex : CRule.HoldsFX rule27.heads rule27 .complex :=
  ⟨by simp [Supported, rule27.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule27_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule27.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule27.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule27.heads]) _ rfl)⟩

theorem rule37_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" rule37.conditions rule37.body rule37.result rule37.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule37) rfl (by decide) fun env hc x hF => ?_
  simp only [rule37, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  obtain ⟨s1, h1⟩ := hc
  obtain ⟨hf0, ⟨⟨H1, R1⟩, V1⟩⟩ := hF
  simp only [mul_eq_zero, not_or] at V1
  obtain ⟨V1a, V1b⟩ := V1
  have R1n : a + b * P.pow x n ≠ 0 := by
    rw [← L.root_sq _ R1]
    exact pow_ne_zero 2 V1b
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := 0) (0) (Nat.cast_zero.symm)
  dsimp only [Heads.coefficient] at hK
  have p1 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  simp only [hdf, hK, L.pow.pow_two, p1, H1, H1v, H1n, V1a, V1b, R1, R1n, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (x) n = X0 at *
  generalize I.root (a + b * P.pow x n) 2 = W0 at *
  field_simp
  ring

theorem rule37_v2fractional_real : CRule.HoldsFX rule37.heads rule37 .real :=
  ⟨by simp [Supported, rule37.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule37_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule37.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule37.heads]) _ rfl)⟩

theorem rule37_v2fractional_complex : CRule.HoldsFX rule37.heads rule37 .complex :=
  ⟨by simp [Supported, rule37.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule37_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule37.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule37.heads]) _ rfl)⟩

theorem rule39_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning) :
    AntiderivRecHoldsF I P "x" rule39.conditions rule39.body rule39.result rule39.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule39) rfl (by decide) fun env hc x hF => ?_
  simp only [rule39, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2⟩ := hc
  obtain ⟨hf0, ⟨H1, H2⟩⟩ := hF
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨j, hj⟩ := natural_succ LP c1 c2
  obtain ⟨K, hK⟩ := exists_coeff hC hf (k := n + -1 * 1) (j) (by linear_combination hj)
  dsimp only [Heads.coefficient] at hK
  have p1 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * ((a + b * P.pow x n))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow (x) n * (((x)) ^ 2)⁻¹) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hK, mul_ne_zero_iff, mul_eq_zero]
  simp only [hdf, hK, L.pow.pow_two, p1, p2, p3, p4, H2, H1, H1v, H2v, H2n, H1n, c1, c2, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize eT0 : a + b * P.pow x n = Y0 at *
  field_simp
  subst eT0
  ring

theorem rule39_v2fractional_real : CRule.HoldsFX rule39.heads rule39 .real :=
  ⟨by simp [Supported, rule39.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule39_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule39.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule39.heads]) _ rfl)⟩

theorem rule39_v2fractional_complex : CRule.HoldsFX rule39.heads rule39 .complex :=
  ⟨by simp [Supported, rule39.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule39_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule39.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule39.heads]) _ rfl)⟩

theorem rule45_reduction [CharZero 𝕜] (LP : PolyLaws I P)
    (hP : I.ext.Gives Heads.polyQ.sym Heads.polyQMeaning)
    (hC : I.ext.Gives Heads.coefficient.sym Heads.coeffMeaning)
    (hX : I.ext.Gives Heads.exponent.sym Heads.exponMeaning) :
    AntiderivRecHoldsF I P "x" rule45.conditions rule45.body rule45.result rule45.integrals := by
  have L : Laws I P := LP.toNearLaws.toLaws
  refine L.reduction (derivative% rule45) rfl (by decide) fun env hc x hF => ?_
  simp only [rule45, Conds, CondVal, Doms, Dom, val, withHoles, evalF, DefinedF, evalArgsF,
    DefinedArgsF, condF_pred, evalBodies, evalFns, evalFnsF, eval, evalArgs, Defined, DefinedArgs,
    DefinedSomewhere, DefinedSomewhereF, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, Smooth, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  have h2 : P.pow (2 : 𝕜) (-1) = 2⁻¹ := by simpa using L.pow.pow_int 2 (-1)
  simp only [h2, true_or, true_and] at hF ⊢
  generalize env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨⟨_, e0⟩, c1⟩, c2, c3, c4, c5⟩ := hc
  obtain ⟨⟨H1, hf0⟩, ⟨H2, H3⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have hXn : P.pow x n = P.pow x (n * 2⁻¹) ^ 2 := (L.shift (v := x) (e := n) (r := P.pow x (n * 2⁻¹) ^ 2) (2) (0) H1
      (by ring) (by push_cast; ring) (by simp only [pow_zero, zpow_zero, zpow_ofNat, mul_one])).2
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, I.ext.fnDefined "P3" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ := coefficients_three LP hC hX hf c1
  dsimp only [Heads.coefficient] at hk0 hk1 hk2 hk3 hv
  have p1 := L.shift (v := x) (e := n * 2⁻¹ + -1) (r := P.pow (x) (n * 2⁻¹) * ((x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * P.pow x n) (e := p + -1) (r := P.pow (a + b * P.pow x n) p * ((a + b * P.pow x n))⁻¹) (1) ((-1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := x) (e := n + -1) (r := P.pow (x) n * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := a + b * P.pow x n) (e := p + 1) (r := P.pow (a + b * P.pow x n) p * (a + b * P.pow x n)) (1) ((1)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := a + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a + b * P.pow x n) p) (1) ((0)) H3 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H3n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hk0, hk1, hk2, hk3, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv (P.pow x (n * 2⁻¹)), hdf, hk0, hk1, hk2, hk3, L.pow.pow_two, p1, p2, p3, p4, p5, H1, H3, H2, H2v, H1v, H3v, H1n, H3n, H2n, c1, c2, c3, c4, c5, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a + b * P.pow x n) p = X0 at *
  generalize P.pow (x) n = X1 at *
  generalize P.pow (x) (n * 2⁻¹) = X2 at *
  generalize eT0 : a + b * P.pow x n = Y0 at *
  subst hXn
  generalize eD0 : p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rule45_v2fractional_real : CRule.HoldsFX rule45.heads rule45 .real :=
  ⟨by simp [Supported, rule45.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule45_reduction (PolyLaws.realWith E)
      (hE Heads.polyQ (by simp [rule45.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule45.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule45.heads]) _ rfl)⟩

theorem rule45_v2fractional_complex : CRule.HoldsFX rule45.heads rule45 .complex :=
  ⟨by simp [Supported, rule45.heads, Heads.polyQ, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.coefficient, Heads.exponent],
    fun E hE => rule45_reduction (PolyLaws.complexWith E)
      (hE Heads.polyQ (by simp [rule45.heads]) _ rfl)
      (hE Heads.coefficient (by simp [rule45.heads]) _ rfl)
      (hE Heads.exponent (by simp [rule45.heads]) _ rfl)⟩

end OSR.Rubi.S1_1_3_7
