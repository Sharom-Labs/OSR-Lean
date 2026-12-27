module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_06.StatedRules067To088WithExpOfArccoth
public import OSR.Toolkit.NoCommonDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter07.Section07_03_06.ProofsReciprocalPowers -- shake: keep (proof discovery)
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.ReciprocalAffine

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)

theorem rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_real_integer_exponents : rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.Holds .real := Toolkit.mul_exp_reciprocal_affine_holds _ .arctanh _

theorem rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting_holds_complex_integer_exponents : rubi07_03_06Rule088FunctionTimesExpOfArccothOfOneOverLinearRewriting.Holds .complex := Toolkit.mul_exp_reciprocal_affine_holds _ .arctanh _

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open Calculus

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_one _root_.OSR.Toolkit.intValue_two _root_.OSR.Toolkit.intValue_three _root_.OSR.Toolkit.intValue_four _root_.OSR.Toolkit.intValue_five _root_.OSR.Toolkit.intValue_six _root_.OSR.Toolkit.intValue_seven _root_.OSR.Toolkit.intValue_eight _root_.OSR.Toolkit.intValue_nine _root_.OSR.Toolkit.intValue_ten _root_.OSR.Toolkit.intValue_eleven _root_.OSR.Toolkit.intValue_twelve _root_.OSR.Toolkit.intValue_neg_one _root_.OSR.Toolkit.intValue_neg_two _root_.OSR.Toolkit.intValue_neg_three _root_.OSR.Toolkit.intValue_neg_four _root_.OSR.Toolkit.intValue_neg_five _root_.OSR.Toolkit.intValue_neg_six _root_.OSR.Toolkit.intValue_neg_seven _root_.OSR.Toolkit.intValue_neg_eight _root_.OSR.Toolkit.intValue_neg_nine _root_.OSR.Toolkit.intValue_neg_ten _root_.OSR.Toolkit.intValue_neg_eleven _root_.OSR.Toolkit.intValue_neg_twelve _root_.OSR.Toolkit.intValue_ofNat _root_.OSR.Toolkit.intValue_neg_ofNat
open Calculus
open Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `e^(2 k arctanh z)` is the rational function `((1 + z)/(1 - z))^k`. -/
theorem Section07_03_06.exp_two_mul_int_mul_arctanh_eq_zpow {z : ℂ} (h1 : 1 + z ≠ 0) (h2 : 1 - z ≠ 0) (k : ℤ) :
    Complex.exp (2 * k * ComplexFunctions.arctanh z) = ((1 + z) / (1 - z)) ^ k := by
  rw [ComplexFunctions.arctanh, show 2 * (k : ℂ) * ((Complex.log (1 + z) - Complex.log (1 - z)) / 2) =
    k * (Complex.log (1 + z) - Complex.log (1 - z)) by ring, Complex.exp_int_mul, Complex.exp_sub,
    Complex.exp_log h1, Complex.exp_log h2]

/-- `rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting` over ℂ, off the branch cuts of `arctanh(c (a + b x))`. -/
theorem rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.heads rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.heads], fun E hE => ⟨?_, ?_⟩⟩
  · change BranchCutsAreThin _ _ "x" rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.conditions rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.body _
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t _ e he => ?_
    have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])
    have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])
    have h1 := (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hc
    rcases List.mem_pair.1 he with rfl | rfl
    · exact ⟨.of_forall fun v => by simp [DefinedWithPowers],
        (h1.const_add 1).congr fun v => by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting, evalWithPowers]⟩
    · exact ⟨.of_forall fun v => by simp [DefinedWithPowers],
        ((h1.const_mul (c := -1) (by simp)).const_add 1).congr fun v => by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting, evalWithPowers]⟩
  · change ReductionHoldsForAllExponents _ _ "x" rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.conditions (undefinedOnBranchCutsOf rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.body _) rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.result
      rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.integrals
    refine reductionHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_
    have hn := hcs (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])
    obtain ⟨k, hk⟩ : ∃ k : ℤ, env "n" * (2 : ℂ)⁻¹ = k := by
      obtain ⟨-, k, hk⟩ := hn
      have hk := (intValue?_eq_some_iff _ _).1 hk
      exact ⟨k, by simpa [evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_neg_one] using hk⟩
    have hn2 : env "n" = 2 * k := by linear_combination 2 * hk
    have hw : ∀ᶠ v in 𝓝 t, 1 + env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane ∧
        1 - env "c" * (env "a" + env "b" * v) ∈ Complex.slitPlane := hF.mono fun v hv => by
      have h1 := (hv.2 _ (List.mem_pair.2 (.inl rfl))).2
      have h2 := (hv.2 _ (List.mem_pair.2 (.inr rfl))).2
      exact ⟨by simpa [evalWithPowers] using h1, by simpa [evalWithPowers, sub_eq_add_neg] using h2⟩
    have hB : ∀ᶠ v in 𝓝 t, env "c" * (env "a" + env "b" * v) ≠ 0 := by
      have h1 := ne_zero_of_definedWithPowers_inv (E := E) (env := env) (x := "x") (t := t)
        (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))
        (hF.mono fun v hv => (definedWithPowers_of_containsSubterm rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.body (by decide)).1 hv.1)
      simpa [evalWithPowers] using h1
    refine ⟨?_, fun Φ hΦ => ⟨.of_forall fun v => ?_, ?_⟩⟩
    · simp only [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting, List.mem_singleton, forall_eq]
      exact hw.mono fun v hv => by
        have h : (1 + env "c" * (env "a" + env "b" * v)) ∈ Complex.slitPlane ∧
          (1 - env "c" * (env "a" + env "b" * v)) ∈ Complex.slitPlane := hv
        simpa [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using h
    · simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complexWithHeads, Complex.cpow_neg_one, hk,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
    · have h1 := (hΦ _ (List.mem_singleton.2 rfl)).const_mul ((-1 : ℂ) ^ k)
      refine (h1.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · obtain ⟨m1, m2⟩ := hw.self_of_nhds
        have m1 := Complex.slitPlane_ne_zero m1
        have m2 := Complex.slitPlane_ne_zero m2
        have m0 := hB.self_of_nhds
        simp only [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting, evalWithPowers, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, FieldInterpretation.fn,
          Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
          Int.cast_neg, Int.cast_one, Complex.cpow_neg_one, hn2]
        generalize env "c" * (env "a" + env "b" * t) = w at *
        change (-1 : ℂ) ^ k * (env "u" * Complex.exp (2 * k * ComplexFunctions.arctanh w)) =
          env "u" * Complex.exp (2 * k * ComplexFunctions.arctanh w⁻¹)
        have e1 : 1 + w⁻¹ = (1 + w) / w := by field_simp; ring
        have e2 : 1 - w⁻¹ = -(1 - w) / w := by field_simp; ring
        rw [Section07_03_06.exp_two_mul_int_mul_arctanh_eq_zpow m1 m2, Section07_03_06.exp_two_mul_int_mul_arctanh_eq_zpow (e1 ▸ div_ne_zero m1 m0)
          (e2 ▸ div_ne_zero (neg_ne_zero.2 m2) m0), e1, e2, mul_left_comm, ← mul_zpow]
        congr 2
        field_simp
      · simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting, evalWithPowers, assignmentWithIntegralValues, PowerExtension.complexWithHeads, Complex.cpow_neg_one, hk]

theorem rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.heads rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting .complex := .of_off_all_cuts (by decide) rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `arctanh (1/w)` is real for `|w| > 1` and `arctanh w` for `|w| < 1`. -/
theorem rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting_no_common_real_domain : rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.NoCommonRealDomain rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting.heads := by
  refine CalculusRule.noCommonRealDomain_of_not_resultAndIntegrandsDefinedAt fun E _ env _ v hF hO => ?_
  obtain ⟨w, hw, -, hI⟩ := hO
  have hI := hI _ (List.mem_singleton_self _)
  have ha : w "a" = env "a" := by rw [hw "a" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])]; simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting]
  have hb : w "b" = env "b" := by rw [hw "b" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])]; simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting]
  have hc : w "c" = env "c" := by rw [hw "c" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])]; simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting]
  have hx : w "x" = v := by rw [hw "x" (by simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting])]; simp [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting]
  simp only [rubi07_03_06Rule082FunctionTimesExpOfArccothOfLinearRewriting, List.lookup] at hF hI
  simp only [DefinedWithPowers, evalWithPowers, ha, hb, hc, hx, ↓evalWithPowers_pow_neg_one, ↓definedWithPowers_pow_neg_one_iff] at hF hI
  simp [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, -mul_inv_rev] at hF hI
  have h3 : env "c" * (env "a" + env "b" * v) ≠ 0 := mul_ne_zero hF.1.1 hF.1.2
  generalize env "c" * (env "a" + env "b" * v) = z at *
  have h1 : z ^ 2 < 1 := by nlinarith [hI.1, hI.2]
  have h2 : (z⁻¹) ^ 2 < 1 := by nlinarith [hF.2.1, hF.2.2]
  have h4 : z ^ 2 * (z⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_nonneg z, sq_nonneg z⁻¹]

end

end OSR.Rubi
