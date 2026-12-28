module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.SignCalc
import Mathlib.Data.String.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule035XPowerTimesSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule036XPowerTimesCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule045XPowerTimesPowerOfSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule046XPowerTimesPowerOfCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule047XPowerTimesPowerOfSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule048XPowerTimesPowerOfCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule049XPowerTimesPowerOfSinOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRule050XPowerTimesPowerOfCosOfBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules029To034OfXPowerBySubstitution -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules037To038OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules043To044OfXPowerByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Raising the monomial order in weighted trigonometric reductions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Both monomial orders may be arbitrary, subject to the two written divisors. -/
def rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction with
  id := "integration.rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:47"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.conditions rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.result rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H2, H1⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 : P.powDefined x m ∧ P.pow x m = P.pow x m := ⟨H3, rfl⟩
  have hp2 : P.powDefined x n ∧ P.pow x n = P.pow x n := ⟨H4, rfl⟩
  have hp3 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 0 1 (m + 1) H3 H4 (by push_cast; ring)
  have hp4 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 1 1 (m + n + 1) H3 H4 (by push_cast; ring)
  have hp5 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 0 0 (m + 1 + -1) H3 H4 (by push_cast; ring)
  have hp6 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 0 1 (-1) (n + -1) H3 H4 (by push_cast; ring)
  have hp7 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 1 0 (m + n + 1 + -1) H3 H4 (by push_cast; ring)
  have hp8 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 2 0 (m + 2 * n) H3 H4 (by push_cast; ring)
  simp only [zpow_zero, zpow_one, zpow_neg, zpow_ofNat, mul_one, one_mul] at hp3 hp4 hp5 hp6 hp7 hp8
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hp9 := L.shift (v := I.sin (a + b * P.pow x n)) (e := p + -1 * 1) (r := P.pow (I.sin
      (a + b * P.pow x n)) p * (I.sin (a + b * P.pow x n))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := I.sin (a + b * P.pow x n)) (e := p + -1) (r := P.pow (I.sin
      (a + b * P.pow x n)) p * (I.sin (a + b * P.pow x n))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := I.sin (a + b * P.pow x n)) (e := p + -1 * 1 + -1) (r := P.pow (I.sin
      (a + b * P.pow x n)) p * (I.sin (a + b * P.pow x n) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := I.sin (a + b * P.pow x n)) (e := p + -1 * 2) (r := P.pow (I.sin
      (a + b * P.pow x n)) p * (I.sin (a + b * P.pow x n) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp9.2, hp10.2, hp11.2, hp12.2]
  refine ⟨⟨⟨hp8.1, hp2.1, H5⟩, hp8.1, hp2.1, hp12.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp2.1, H5⟩, H2⟩, ⟨⟨hp4.1, hp2.1⟩,
      hp2.1, hp9.1⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.sin (a + b * P.pow x n)) p * (P.pow x n) ^ 2 * P.pow x m * b ^ 2 * p *
      n ^ 2 * (p - 1))) / ((m + 1) * I.sin (a + b * P.pow x n) ^ 2 * (n +
      m + 1))) (L.fn.cos_sq_eq (a + b * P.pow x n)) ?_
  have hx1 : I.sin (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H3)
  rw [show n + m + 1 = m + n + 1 by ring]
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.sin (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.cos (a + b * X2) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "b" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane,
    Complex.slitPlane, hpos, ne_of_gt hpos]

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have hpos : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  norm_num [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane,
    Complex.slitPlane, hpos, ne_of_gt hpos]
  have h : 0 < (Complex.sin 1).re := by rw [← Complex.ofReal_one, Complex.sin_ofReal_re]; exact hpos
  tauto

/-- Both monomial orders may be arbitrary, subject to the two written divisors. -/
def rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction with
  id := "integration.rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:48"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)] }

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.conditions rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.result rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨H2, H1⟩ := hc
  obtain ⟨H3, H4, H5⟩ := hF
  have hp1 : P.powDefined x m ∧ P.pow x m = P.pow x m := ⟨H3, rfl⟩
  have hp2 : P.powDefined x n ∧ P.pow x n = P.pow x n := ⟨H4, rfl⟩
  have hp3 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 0 1 (m + 1) H3 H4 (by push_cast; ring)
  have hp4 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 1 1 (m + n + 1) H3 H4 (by push_cast; ring)
  have hp5 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 0 0 (m + 1 + -1) H3 H4 (by push_cast; ring)
  have hp6 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 0 1 (-1) (n + -1) H3 H4 (by push_cast; ring)
  have hp7 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 1 0 (m + n + 1 + -1) H3 H4 (by push_cast; ring)
  have hp8 := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 2 0 (m + 2 * n) H3 H4 (by push_cast; ring)
  simp only [zpow_zero, zpow_one, zpow_neg, zpow_ofNat, mul_one, one_mul] at hp3 hp4 hp5 hp6 hp7 hp8
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hp9 := L.shift (v := I.cos (a + b * P.pow x n)) (e := p + -1 * 1) (r := P.pow (I.cos
      (a + b * P.pow x n)) p * (I.cos (a + b * P.pow x n))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := I.cos (a + b * P.pow x n)) (e := p + -1) (r := P.pow (I.cos
      (a + b * P.pow x n)) p * (I.cos (a + b * P.pow x n))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp11 := L.shift (v := I.cos (a + b * P.pow x n)) (e := p + -1 * 1 + -1) (r := P.pow (I.cos
      (a + b * P.pow x n)) p * (I.cos (a + b * P.pow x n) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp12 := L.shift (v := I.cos (a + b * P.pow x n)) (e := p + -1 * 2) (r := P.pow (I.cos
      (a + b * P.pow x n)) p * (I.cos (a + b * P.pow x n) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp9.2, hp10.2, hp11.2, hp12.2]
  refine ⟨⟨⟨hp8.1, hp2.1, H5⟩, hp8.1, hp2.1, hp12.1⟩, ⟨⟨⟨⟨⟨hp3.1, hp2.1, H5⟩, H2⟩, ⟨⟨hp4.1, hp2.1⟩,
      hp2.1, hp9.1⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (I.cos (a + b * P.pow x n)) p * (P.pow x n) ^ 2 * P.pow x m * b ^ 2 * p *
      n ^ 2 * (p - 1))) / ((m + 1) * I.cos (a + b * P.pow x n) ^ 2 * (n +
      m + 1))) (L.fn.cos_sq_eq (a + b * P.pow x n)) ?_
  have hx1 : I.cos (a + b * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H3)
  rw [show n + m + 1 = m + n + 1 by ring]
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.cos (a + b * X2) = X3 at *
  generalize P.pow X3 p = X4 at *
  generalize I.sin (a + b * X2) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "b" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have hpos : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane,
    Complex.slitPlane, hpos, ne_of_gt hpos]

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "b" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  have hpos : 0 < Real.cos 1 := Real.cos_one_pos
  norm_num [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane,
    Complex.slitPlane, hpos, ne_of_gt hpos]
  have h : 0 < (Complex.cos 1).re := by rw [← Complex.ofReal_one, Complex.cos_ofReal_re]; exact hpos
  tauto

end OSR.Rubi
