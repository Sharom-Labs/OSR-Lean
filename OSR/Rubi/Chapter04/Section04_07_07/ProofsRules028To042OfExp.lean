module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.MiscellaneousTrigonometric
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.7 #26.** -/
theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hC : ∀ v, I.cos (2 * v) = 2 * I.cos v ^ 2 - 1) :
    ReductionHolds I "x" rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.conditions rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.body rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.result
      rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting])
  have heq := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0))
    (by simp [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting, Defined, eval, hkn] at h
  have hneg : n < 0 := Toolkit.toInt_lt_of_lt hlt hkn 0 (by simpa [Condition.Holds, Defined, eval] using hgt.2.2)
  have hg : env "g" = env "f" := by
    simp [Condition.Holds, Defined, eval] at heq
    linear_combination -heq
  have h2n : I.toInt? (2 * env "n") = some (2 * n) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkn]; push_cast; ring)
  have hid : ∀ w, env "f" + env "g" * I.cos (env "d" + env "e" * w) =
      2 * env "f" * I.cos (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 := by
    intro w
    rw [hg, show env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, hC]
    ring
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.body →
      env "f" + env "g" * I.cos (env "d" + env "e" * w) ≠ 0 := by
    intro w h
    have h2 := h.2
    simp [Defined, eval, hkn, hneg] at h2
    exact h2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hne := hD w hw
    rw [hid w] at hne
    refine ⟨hw.1, ?_⟩
    simp [Defined, eval, h2n, Toolkit.toInt_neg_one]
    intro _ h0
    exact hne (by rw [h0]; ring)
  · have hne := hD t hF.self_of_nhds
    rw [hid t] at hne
    have hf0 : env "f" ≠ 0 := fun h => hne (by rw [h]; ring)
    exact Eventually.of_forall fun _ => by
      simp [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting, Defined, eval, assignmentWithIntegralValues, hkn, hf0]
  · simp only [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.result) = fun w => 2 ^ n * env "f" ^ n * Φ "I1" w := by
      funext w
      simp [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting, eval, assignmentWithIntegralValues, hkn]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting, eval, hkn, h2n, Toolkit.toInt_neg_one]
    rw [hid t, zpow_mul, zpow_ofNat, mul_zpow, mul_zpow]
    ring

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_real_integer_exponents : rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.Holds .real :=
  rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff fun v => Real.cos_two_mul v

theorem rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_complex_integer_exponents : rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting.Holds .complex :=
  rubi04_07_07Rule028ExpTimesPowerOfLinearInCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff fun v => Complex.cos_two_mul v

/-- **4.7.7 #27.** -/
theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hC : ∀ v, I.cos (2 * v) = 1 - 2 * I.sin v ^ 2) :
    ReductionHolds I "x" rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.conditions rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.body rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.result
      rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.int 0) (.var "n")) (by simp [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting])
  have heq := hc (.eq (.app2 .add (.var "f") (.var "g")) (.int 0))
    (by simp [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting])
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting, Defined, eval, hkn] at h
  have hneg : n < 0 := Toolkit.toInt_lt_of_lt hlt hkn 0 (by simpa [Condition.Holds, Defined, eval] using hgt.2.2)
  have hg : env "g" = -env "f" := by
    simp [Condition.Holds, Defined, eval] at heq
    linear_combination heq
  have h2n : I.toInt? (2 * env "n") = some (2 * n) :=
    (I.toInt?_eq _ _).2 (by rw [Toolkit.eq_intCast_of_toInt hkn]; push_cast; ring)
  have hid : ∀ w, env "f" + env "g" * I.cos (env "d" + env "e" * w) =
      2 * env "f" * I.sin (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 := by
    intro w
    rw [hg, show env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, hC]
    ring
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.body →
      env "f" + env "g" * I.cos (env "d" + env "e" * w) ≠ 0 := by
    intro w h
    have h2 := h.2
    simp [Defined, eval, hkn, hneg] at h2
    exact h2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hne := hD w hw
    rw [hid w] at hne
    refine ⟨hw.1, ?_⟩
    simp [Defined, eval, h2n, Toolkit.toInt_neg_one]
    intro _ h0
    exact hne (by rw [h0]; ring)
  · have hne := hD t hF.self_of_nhds
    rw [hid t] at hne
    have hf0 : env "f" ≠ 0 := fun h => hne (by rw [h]; ring)
    exact Eventually.of_forall fun _ => by
      simp [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting, Defined, eval, assignmentWithIntegralValues, hkn, hf0]
  · simp only [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.integrals.map (·.1)) Φ "x" w)
        rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.result) = fun w => 2 ^ n * env "f" ^ n * Φ "I1" w := by
      funext w
      simp [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting, eval, assignmentWithIntegralValues, hkn]
    rw [hfun]
    refine (hΦ.const_mul _).congr_deriv ?_
    simp [rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting, eval, hkn, h2n, Toolkit.toInt_neg_one]
    rw [hid t, zpow_mul, zpow_ofNat, mul_zpow, mul_zpow]
    ring

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_real_integer_exponents : rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.Holds .real :=
  rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff fun v => by
    simp only [FieldInterpretation.real]
    rw [Real.cos_two_mul]; linear_combination 2 * Real.sin_sq_add_cos_sq v

theorem rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_complex_integer_exponents : rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting.Holds .complex :=
  rubi04_07_07Rule029ExpTimesPowerOfLinearInCosRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff fun v => by
    simp only [FieldInterpretation.complex]
    rw [Complex.cos_two_mul]; linear_combination 2 * Complex.sin_sq_add_cos_sq v

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi04_07_07Rule041XPowerTimesExpTimesSinReduction` where the denominators of the result are not zero. -/
def rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate : CalculusRule := {rubi04_07_07Rule041XPowerTimesExpTimesSinReduction with
  id := rubi04_07_07Rule041XPowerTimesExpTimesSinReduction.id ++ "Nondegenerate"
  conditions := rubi04_07_07Rule041XPowerTimesExpTimesSinReduction.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate.conditions rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate.body
        rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate.result rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate, rubi04_07_07Rule041XPowerTimesExpTimesSinReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl hn1)
  refine ⟨⟨⟨hp1.1, H9⟩, hp1.1, H9⟩, ⟨⟨⟨⟨⟨hp1.1, mul_ne_zero (H1) (H7)⟩, H9⟩, mul_ne_zero (H1)
      (H7)⟩, hb1, mul_ne_zero (H1) (H7)⟩, fun h => absurd h (by decide), ⟨⟨⟨fun h => absurd h
      (by decide), fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h
      (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow F (c * (a + b * x)) = X2 at *
  generalize I.sin (d + e * x) = X3 at *
  generalize I.ln F = X4 at *
  generalize I.cos (d + e * x) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate_holds_real : rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate_holds_complex : rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi04_07_07Rule041XPowerTimesExpTimesSinReductionNondegenerate_holds_of_laws InterpretationLaws.complex (.complex .none)

/-- `rubi04_07_07Rule042XPowerTimesExpTimesCosReduction` where the denominators of the result are not zero. -/
def rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate : CalculusRule := {rubi04_07_07Rule042XPowerTimesExpTimesCosReduction with
  id := rubi04_07_07Rule042XPowerTimesExpTimesCosReduction.id ++ "Nondegenerate"
  conditions := rubi04_07_07Rule042XPowerTimesExpTimesCosReduction.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate.conditions rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate.body
        rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate.result rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate, rubi04_07_07Rule042XPowerTimesExpTimesCosReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inl hn1)
  refine ⟨⟨⟨hp1.1, H9⟩, hp1.1, H9⟩, ⟨⟨⟨⟨⟨hp1.1, mul_ne_zero (H1) (H7)⟩, H9⟩, mul_ne_zero (H1)
      (H7)⟩, hb1, mul_ne_zero (H1) (H7)⟩, fun h => absurd h (by decide), ⟨⟨⟨fun h => absurd h
      (by decide), fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h
      (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow F (c * (a + b * x)) = X2 at *
  generalize I.cos (d + e * x) = X3 at *
  generalize I.ln F = X4 at *
  generalize I.sin (d + e * x) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate_holds_real : rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate.HoldsForAllExponents .real :=
    rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate_holds_complex : rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi04_07_07Rule042XPowerTimesExpTimesCosReductionNondegenerate_holds_of_laws InterpretationLaws.complex (.complex .none)

end

end OSR.Rubi

