module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules027To050OfXPowerTimesSinOrCosOfBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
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
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Sine and cosine integration by parts with the written order divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The order need not lie below −1; only the written divisor must be nonzero. -/
def rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction with
  id := "integration.rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:35"
  conditions := [.int (.var "n"), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors.conditions rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors.result rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, hn3⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H2)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1)
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m *
      (e ^ k1 * x ^ k1)) 1 k1 H1 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn4 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hn5 : e ^ k1 * (m + 1) ≠ 0 := by
    rw [show e ^ k1 * (m + 1) = e ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 hn1)) (hn3)
  refine ⟨⟨hp6.1, hp1.1⟩, ⟨⟨⟨hp2.1, hp1.1⟩, hn4⟩, hp3.1, hn5⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hn6 : m + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize I.sin (c + d * X2) = X4 at *
  generalize I.cos (c + d * X2) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "e" || s = "d" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  norm_num [rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "e" || s = "d" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  norm_num [rubi04_01_12Rule037XPowerTimesSinOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- The order need not lie below −1; only the written divisor must be nonzero. -/
def rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction with
  id := "integration.rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:36"
  conditions := [.int (.var "n"), .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors.conditions rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors.body rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors.result rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
      and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or,
      Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
      Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, hn3⟩ := hc
  obtain ⟨H1, H2⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H2)
      (by ring) (rfl)
  have hp2 := L.shift (v := e * x) (e := m + 1) (r := P.pow (e * x) m * (e * x)) 1 1 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hn1 : e ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination x * h)
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (hn1)
      (by ring) (rfl)
  have hp4 := L.shift (v := e * x) (e := m + 1 + -1) (r := P.pow (e * x) m) 1 0 H1 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1 * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H2) 1 (-1)
      (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1 * x⁻¹) (k1 - 1)
      ((L.pow.ne_zero _ _ H2))
      (by push_cast; ring) (hz1)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp6 := L.shift (v := e * x) (e := m + (k1 : 𝕜)) (r := P.pow (e * x) m *
      (e ^ k1 * x ^ k1)) 1 k1 H1 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn4 : e * (m + 1) ≠ 0 := by
    rw [show e * (m + 1) = e * (m + 1) by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hn5 : e ^ k1 * (m + 1) ≠ 0 := by
    rw [show e ^ k1 * (m + 1) = e ^ k1 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k1 hn1)) (hn3)
  refine ⟨⟨hp6.1, hp1.1⟩, ⟨⟨⟨hp2.1, hp1.1⟩, hn4⟩, hp3.1, hn5⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 hn1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H2)
  have hn6 : m + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize I.cos (c + d * X2) = X4 at *
  generalize I.sin (c + d * X2) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors_holds_real : rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors_holds_complex : rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "e" || s = "d" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  norm_num [rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "e" || s = "d" then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) r.body := by
  norm_num [rubi04_01_12Rule038XPowerTimesCosOfBinomialReductionWithWrittenDivisors, rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

end OSR.Rubi
