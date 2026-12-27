module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #46: rewriting as the same integral. -/
theorem rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.conditions
      rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.body rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.result
      rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_real : rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_complex : rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
  rubi02_03Rule050LinearPowerTimesExpOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi02_03Rule042ExpOfQuadraticUnevaluated_holds_real : rubi02_03Rule042ExpOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi02_03Rule042ExpOfQuadraticUnevaluated_holds_complex : rubi02_03Rule042ExpOfQuadraticUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["v0", "v1", "v2"] (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.conditions rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.body rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.result rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H4))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hb1, hn2⟩, hb1, hn2⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <| rubi02_03Rule044LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.conditions rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.body
        rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.result rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H4))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hb1, hn2⟩, hb1, hn2⟩, ⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_real : rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
    rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_complex : rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
    rubi02_03Rule044LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws InterpretationLaws.complex (.complex .none)

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.conditions rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.body rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.result rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hn2⟩, hb1, hn3⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real .real
    (.real .none)

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
    rubi02_03Rule046LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.conditions rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.body
        rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.result rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * c * d / e := (eq_div_iff (H1)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a (2 * c * d / e) c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H3)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H1)
  refine ⟨⟨hp3.1, H6⟩, ⟨⟨⟨⟨hp1.1, H6⟩, hn2⟩, hb1, hn3⟩, fun h => absurd h (by decide),
      ⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + 2 * c * d / e * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_real : rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.HoldsForAllExponents .real :=
    rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws InterpretationLaws.real .real (.real .none)

theorem rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_complex : rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
    rubi02_03Rule046LinearPowerTimesExpOfQuadraticReductionListCopy_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

theorem rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule047LinearTimesExpOfQuadraticReduction.conditions rubi02_03Rule047LinearTimesExpOfQuadraticReduction.body rubi02_03Rule047LinearTimesExpOfQuadraticReduction.result rubi02_03Rule047LinearTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule047LinearTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule047LinearTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "F" = F, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv) (Or.inr H4)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨hF, ⟨⟨⟨hF, hb1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩, fun h => absurd h (by decide),
      ⟨fun _ => ⟨rfl, hb1, hb1p⟩, fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      ?_⟩
  generalize P.pow F (a + b * x + c * x ^ 2) = X1 at *
  generalize I.ln F = X2 at *
  field_simp
  ring

theorem rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule047LinearTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule047LinearTimesExpOfQuadraticReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <| rubi02_03Rule047LinearTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.conditions rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.body rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.result rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * (d + e
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + e * x) (e := m + -1 * 2) (r := P.pow (d + e * x) m * ((d + e
      * x) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H4)
  have hn1 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H5))
  have hn2 : 2 * c * I.ln F ≠ 0 := by
    rw [show 2 * c * I.ln F = 2 * c * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hb1, hn2⟩, mul_ne_zero (by norm_num) (H4)⟩,
      hb1, hn2⟩, ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + b * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <| rubi02_03Rule048LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.conditions rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.body rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.result rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "F" = F, env "a" = a, env "b" = b,
      env "c" = c at *
  obtain ⟨H1, Ho1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e
      * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  obtain ⟨hb1, hb1p⟩ := K.defined F a b c x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.2) (Or.inr H4)
  have hn3 : e ^ 2 * (m + 1) ≠ 0 := by
    rw [show e ^ 2 * (m + 1) = (m + 1) * e ^ 2 by ring]
    exact mul_ne_zero (hn1) (pow_ne_zero _ H2)
  refine ⟨⟨⟨hp1.1, H7⟩, hp3.1, H7⟩, ⟨⟨⟨⟨⟨hp1.1, H7⟩, hn2⟩, hb1, hn3⟩, hb1, hn3⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow F (a + b * x + c * x ^ 2) = X2 at *
  generalize I.ln F = X3 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_real : rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .real := rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.real .real
    (.real .none)

theorem rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_complex : rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["a", "b", "c"] (by decide) <|
    rubi02_03Rule049LinearPowerTimesExpOfQuadraticReduction_holds_of_laws InterpretationLaws.complex .complex (.complex .none)

end

end OSR.Rubi
