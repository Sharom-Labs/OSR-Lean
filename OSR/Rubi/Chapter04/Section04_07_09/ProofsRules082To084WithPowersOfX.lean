module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_09.StatedRules080To100WithSquareOfSumOfSinOrCosAndX
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- counterexample: at a = b = c = m = n = 1, d = -1 the conditions hold and the integrand x sin x/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/(x sin x) is not defined at x = π (Lean theorems rubi479r82_counterexample_real and rubi479r82_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction_not_holds_real_integer_exponents : ¬ rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.Holds .real := by
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.conditions rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.body rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.result rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.integrals
  have hg : ∀ᶠ w in 𝓝 (Real.pi), Real.sin w + -1 * w * Real.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℝ => Real.sin w + -1 * w * Real.cos w) (Real.pi) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Real.sin_pi, Real.cos_pi]
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "m" ∨ s = "n" then 1 else if s = "d" then -1 else 0) (Real.pi) ?_ ?_ ⟨rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.integrals[0]!, by simp [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction], ?_⟩
  · simp [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one] <;> norm_num
  · filter_upwards [hg] with w hw
    simp [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
    simpa [neg_mul] using hw
  · simp [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction, Defined, eval, FieldInterpretation.real, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Real.sin_pi]
    norm_num [Toolkit.intValue_neg_one]

/-- counterexample: at a = b = c = m = n = 1, d = -1 the conditions hold and the integrand x sin x/(sin x - x cos x)² is defined near x = π, but the residual integrand 1/(x sin x) is not defined at x = π (Lean theorems rubi479r82_counterexample_real and rubi479r82_counterexample_complex). RUBI excludes this case by its rule order or by evaluation; the v1 rule, stated on its own, needs a condition that this migration does not add. -/
theorem rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction_not_holds_complex_integer_exponents : ¬ rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.conditions rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.body rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.result rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.integrals
  have hg : ∀ᶠ w in 𝓝 ((Real.pi : ℂ)), Complex.sin w + -1 * w * Complex.cos w ≠ 0 := by
    have hc : ContinuousAt (fun w : ℂ => Complex.sin w + -1 * w * Complex.cos w) ((Real.pi : ℂ)) := by fun_prop
    refine hc.eventually_ne ?_
    simp [Complex.sin_pi, Complex.cos_pi]
  refine not_reductionHolds_of_residual_integrand_undefined (fun s => if s = "a" ∨ s = "b" ∨ s = "c" ∨ s = "m" ∨ s = "n" then 1 else if s = "d" then -1 else 0) ((Real.pi : ℂ)) ?_ ?_ ⟨rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.integrals[0]!, by simp [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction], ?_⟩
  · simp [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one] <;> norm_num
  · filter_upwards [hg] with w hw
    simp [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
    simpa [neg_mul] using hw
  · simp [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Complex.sin_pi]
    norm_num [Toolkit.intValue_neg_one]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.7.9 #80**, a closed-form antiderivative. -/
theorem rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u)
    (hcd : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hP : ∀ u, I.sin u ^ 2 + I.cos u ^ 2 = 1) (hsin0 : I.sin 0 = 0) :
    AntiderivativeHoldsUnderConditions I "x" rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm.conditions rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm.body
      rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm.result := by
  intro env hc t hF
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.int 0))
    (by simp [rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm])
  have hac : env "a" * env "c" + env "d" = 0 := by
    simpa [Condition.Holds, Defined, eval] using heq.2.2
  have hQ : ∀ w, Defined I (Function.update env "x" w) rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm.body →
      env "c" * I.sin (env "a" * w) + env "d" * w * I.cos (env "a" * w) ≠ 0 := by
    intro w h
    simp [rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one] at h
    exact h
  have ht0 : t ≠ 0 := by
    intro h0
    have hq := hQ t hF.self_of_nhds
    rw [h0] at hq
    simp [hsin0] at hq
  have hd0 : env "d" ≠ 0 := by
    intro hd
    have hq := hQ t hF.self_of_nhds
    rw [hd] at hac hq
    have : env "a" = 0 ∨ env "c" = 0 := by simpa using hac
    rcases this with ha | hc0
    · rw [ha] at hq; simp [hsin0] at hq
    · rw [hc0] at hq; simp at hq
  have ha0 : env "a" ≠ 0 := by
    intro ha
    apply hd0
    rw [ha] at hac
    simpa using hac
  refine ⟨?_, ?_⟩
  · filter_upwards [hF, eventually_ne_nhds ht0] with w hw hw0
    have hq := hQ w hw
    simp [rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm, Defined, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, hd0, ha0, hw0]
    rwa [add_comm] at hq
  · have hfun : (fun w => eval I (Function.update env "x" w) rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm.result) = fun w =>
        (env "d" ^ 2 * w)⁻¹ + I.sin (env "a" * w) * (env "a" * env "d" * w *
          (env "d" * w * I.cos (env "a" * w) + env "c" * I.sin (env "a" * w)))⁻¹ := by
      funext w
      simp [rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one]
    rw [hfun]
    have hSd : ∀ w, HasDerivAt (fun w => I.sin (env "a" * w)) (I.cos (env "a" * w) * env "a") w :=
      fun w => by
        have h := (hs (env "a" * w)).comp w ((hasDerivAt_id' w).const_mul (env "a"))
        simp only [mul_one] at h
        exact h
    have hCd : ∀ w, HasDerivAt (fun w => I.cos (env "a" * w)) (-I.sin (env "a" * w) * env "a") w :=
      fun w => by
        have h := (hcd (env "a" * w)).comp w ((hasDerivAt_id' w).const_mul (env "a"))
        simp only [mul_one] at h
        exact h
    have hq := hQ t hF.self_of_nhds
    have hR : env "d" * t * I.cos (env "a" * t) + env "c" * I.sin (env "a" * t) ≠ 0 := by
      rwa [add_comm] at hq
    have hden1 : env "d" ^ 2 * t ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) ht0
    have hden2 : env "a" * env "d" * t *
        (env "d" * t * I.cos (env "a" * t) + env "c" * I.sin (env "a" * t)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hd0) ht0) hR
    have hA := ((hasDerivAt_id t).const_mul (env "d" ^ 2)).inv hden1
    have hRd := (((hasDerivAt_id t).const_mul (env "d")).mul (hCd t)).add
      ((hSd t).const_mul (env "c"))
    have hB := (((hasDerivAt_id t).const_mul (env "a" * env "d")).mul hRd).inv hden2
    have key := hA.add ((hSd t).mul hB)
    convert key using 1
    · funext w
      simp [Pi.mul_apply]
    · simp [rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm, eval, Toolkit.toInt_two, Toolkit.toInt_neg_one, Pi.mul_apply]
      have hR1 : I.sin (env "a" * t) * env "c" + t * env "d" * I.cos (env "a" * t) ≠ 0 := by
        intro h; apply hq; linear_combination h
      have hR2 : t * env "d" * I.cos (env "a" * t) + I.sin (env "a" * t) * env "c" ≠ 0 := by
        intro h; apply hq; linear_combination h
      field_simp
      set sS := I.sin (env "a" * t)
      set cC := I.cos (env "a" * t)
      set a := env "a"
      set c := env "c"
      set d := env "d"
      have hPt : sS ^ 2 + cC ^ 2 = 1 := hP _
      linear_combination (c*(a*c + d)*(-cC^2*c^2 + 5*cC^2*d^2*t^2 + 4*cC*sS*c*d*t + sS^2*c^2 + c^2)) * hPt + (cC^4*c^3 - 5*cC^4*c*d^2*t^2 - 4*cC^3*sS*c^2*d*t + 2*cC^3*sS*d^3*t^3 - 2*cC^2*c^3 + 5*cC^2*c*d^2*t^2 + 4*cC*sS*c^2*d*t + c^3) * hac

theorem rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm_holds_real_integer_exponents : rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm.Holds .real :=
  rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.sin_sq_add_cos_sq Real.sin_zero

theorem rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm_holds_complex_integer_exponents : rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm.Holds .complex :=
  rubi04_07_09Rule082SinSquaredOverSquareOfSumOfSinAndXClosedForm_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_sin Complex.hasDerivAt_cos
    Complex.sin_sq_add_cos_sq Complex.sin_zero

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.conditions rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.body rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.result rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "m" = m, env "a" = a, env "n" = n, env "c" = c, env "d" = d at *
  obtain ⟨hq1, rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : d = -(a * c) := by linear_combination hq1
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1) (r := P.pow (b * x) (2 + -1 * n) *
      (b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := I.sin (a * x)) (e := n + -1 * 1) (r := P.pow (I.sin (a * x)) n * (I.sin
      (a * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 1 + -1) (r := P.pow (b * x)
      (2 + -1 * n) * ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := I.sin (a * x)) (e := n + -1 * 1 + -1) (r := P.pow (I.sin (a * x)) n *
      (I.sin (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := b * x) (e := 2 + -1 * n + -1 * 2) (r := P.pow (b * x) (2 + -1 * n) *
      ((b * x) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.shift (v := I.sin (a * x)) (e := n + -1 * 2) (r := P.pow (I.sin (a * x)) n * (I.sin
      (a * x) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn1 : a * I.cos (a * x) * x - I.sin (a * x) ≠ 0 := fun h => H9 (by
      linear_combination (c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x))) * h)
  have hn2 : a * (-(a * c)) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x)) ≠ 0 := by
    rw [show a * (-(a * c)) * (c * I.sin (a * x) + (-(a * c)) * x * I.cos
        (a * x)) = a ^ 2 * c ^ 2 * (a * I.cos (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ H3) (pow_ne_zero _ H5)) (hn1)
  refine ⟨⟨hp5.1, hp6.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn2⟩, pow_ne_zero _ (H6)⟩, ?_⟩
  have hx1 : I.sin (a * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn3 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination b * h)
  have hn4 : c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) ≠ 0 := by
    rw [show c * I.sin (a * x) + (-(a * c)) * x * I.cos (a * x) = (-1) * c * (a * I.cos
        (a * x) * x - I.sin (a * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  generalize I.sin (a * x) = X1 at *
  generalize P.pow X1 n = X2 at *
  generalize P.pow (b * x) (2 + -1 * n) = X3 at *
  generalize I.cos (a * x) = X4 at *
  generalize eD1 : c * X1 + (-(a * c)) * x * X4 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction_holds_real : rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.HoldsForAllExponents .real := rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction_holds_complex : rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_07_09Rule084XPowerTimesSinPowerOverSquareOfSumOfSinAndXReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
