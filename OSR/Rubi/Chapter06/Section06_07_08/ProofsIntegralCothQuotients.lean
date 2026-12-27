module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.IntegralCutPointInstances
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules031To036ByRewriting
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ScaledXCutInstances

@[expose] public section

/-! # Quotients of integral powers of the coth exponential bases -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem integral_coth_quotient {E : HeadInterpretation ℂ} {u : ℂ} {j : ℤ}
    (hFn : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .coth u)
    (hPow : (PowerExtension.complexWithHeads E).powDefined
      ((FieldInterpretation.complex.withHeadInterpretation E).fn .coth u) j) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let A := -1 + (-1) * I.exp u ^ 2
    let B := 1 + (-1) * I.exp u ^ 2
    P.powDefined A j ∧ P.powDefined B j ∧ P.pow B j ≠ 0 ∧
      P.pow A j * (P.pow B j)⁻¹ = P.pow (I.fn .coth u) j := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  let A := -1 + (-1) * I.exp u ^ 2
  let B := 1 + (-1) * I.exp u ^ 2
  have hB : B ≠ 0 := by
    intro h
    apply L.fn.coth_ne u hFn
    have hE := L.fn.exp_ne u
    have hc : I.fn .sinh u = B * (-(I.exp u)⁻¹ * 2⁻¹) := by
      rw [L.fn.sinh_exp]
      dsimp only [B, I] at hE ⊢
      field_simp
      ring
    rw [hc, h, zero_mul]
  have he := (Section06_07_08.coth_eq_exp_sq_quotient L.fn u hB).2
  have hA : A ≠ 0 := by
    intro h
    exact L.pow.ne_zero _ _ hPow (by rw [he, show -1 + (-1) * I.exp u ^ 2 = A from rfl, h, zero_mul])
  refine ⟨L.pow.int_defined _ _ hA, L.pow.int_defined _ _ hB, L.pow_ne (L.pow.int_defined _ _ hB), ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, he, mul_zpow, inv_zpow]

/-- An integral outer order makes the quotient law valid across the new base's cut. -/
def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder : CalculusRule :=
  { rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder"
    offCutReal := []
    offCutComplex := [.var "x"]
    conditions := [.int (.var "p")] }

noncomputable def rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder.heads : List HeadSemantics := []

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder.heads rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder.heads], fun E _ =>
    ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  intro env hc t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  obtain ⟨j, hj⟩ : ∃ j : ℤ, env "p" = j := by
    simpa [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] using hc (.int (.var "p")) (List.mem_singleton_self _)
  have hG : ∀ᶠ x in 𝓝 t,
      DefinedWithPowers I P (Function.update env "x" x) rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder.integrals.head!.2 ∧
      evalWithPowers I P (Function.update env "x" x) rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder.integrals.head!.2 =
        evalWithPowers I P (Function.update env "x" x) (undefinedOnBranchCutsOf rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder.body [.var "x"]) :=
    hF.mono fun x hx => by
      obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx
      have hv : Section06_07_08.HasExponentialPowers I P x :=
        .complex (by simpa [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting, CalculusRule.awayFromBranchCuts, evalWithPowers] using
          (h2 (.var "x") (List.mem_singleton_self _)).2)
      have he := Section06_07_08.exp_mul_pow_eq_exp_sq L.fn hv (env "a") (env "b") (env "d")
      have hp := (hv.2 (2 * env "b" * env "d")).1
      simp [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting, CalculusRule.awayFromBranchCuts, undefinedAtZerosOf, DefinedWithPowers, evalWithPowers, L.pow.pow_neg_one, hj] at h1
      obtain ⟨dA, dB, hB, eq⟩ := integral_coth_quotient (E := E) h1.1.2 h1.2
      rw [evalWithPowers_undefinedOnBranchCutsOf]
      simp [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, hj, neg_mul]
      rw [he, L.pow.pow_neg_one]
      simp only [neg_one_mul] at dA dB hB eq
      exact ⟨⟨⟨hp, dA⟩, ⟨hp, dB⟩, Or.inl hB⟩, eq⟩
  simp only [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting, CalculusRule.awayFromBranchCuts, List.mem_singleton, forall_eq]
  refine ⟨hG.mono fun x hx => hx.1, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  refine HasDerivAt.congr_deriv ?_ (hG.self_of_nhds).2
  simpa [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting, evalWithPowers, assignmentWithIntegralValues, neg_mul] using hΦ

/-- An integral outer order makes the quotient law valid across the new base's cut. -/
def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder : CalculusRule :=
  { rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder"
    offCutReal := []
    offCutComplex := [.var "x"]
    conditions := [.int (.var "p")] }

noncomputable def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder.heads : List HeadSemantics := []

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder.heads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder.heads], fun E _ =>
    ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  intro env hc t hF
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  obtain ⟨j, hj⟩ : ∃ j : ℤ, env "p" = j := by
    simpa [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] using hc (.int (.var "p")) (List.mem_singleton_self _)
  have hG : ∀ᶠ x in 𝓝 t,
      DefinedWithPowers I P (Function.update env "x" x) rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder.integrals.head!.2 ∧
      evalWithPowers I P (Function.update env "x" x) rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder.integrals.head!.2 =
        evalWithPowers I P (Function.update env "x" x) (undefinedOnBranchCutsOf rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder.body [.var "x"]) :=
    hF.mono fun x hx => by
      obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx
      have hv : Section06_07_08.HasExponentialPowers I P x :=
        .complex (by simpa [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, CalculusRule.awayFromBranchCuts, evalWithPowers] using
          (h2 (.var "x") (List.mem_singleton_self _)).2)
      have he := Section06_07_08.exp_mul_pow_eq_exp_sq L.fn hv (env "a") (env "b") (env "d")
      have hp := (hv.2 (2 * env "b" * env "d")).1
      simp [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, CalculusRule.awayFromBranchCuts, undefinedAtZerosOf, DefinedWithPowers, evalWithPowers, L.pow.pow_neg_one, hj] at h1
      obtain ⟨dA, dB, hB, eq⟩ := integral_coth_quotient (E := E) h1.2.1.2 h1.2.2
      rw [evalWithPowers_undefinedOnBranchCutsOf]
      simp [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, hj, neg_mul]
      rw [he, L.pow.pow_neg_one, mul_assoc (P.pow (env "e" * x) (env "m"))]
      simp only [neg_one_mul] at dA dB hB eq
      exact ⟨⟨⟨h1.1, hp, dA⟩, ⟨hp, dB⟩, Or.inl hB⟩, congrArg (_ * ·) eq⟩
  simp only [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, CalculusRule.awayFromBranchCuts, List.mem_singleton, forall_eq]
  refine ⟨hG.mono fun x hx => hx.1, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  refine HasDerivAt.congr_deriv ?_ (hG.self_of_nhds).2
  simpa [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, evalWithPowers, assignmentWithIntegralValues, neg_mul] using hΦ

noncomputable def integralCothSample (s : String) : ℂ := if s = "a" then 2 else 1

private theorem integral_coth_sample_near : ∀ᶠ x : ℂ in 𝓝 1,
    x ∈ Complex.slitPlane ∧ Complex.sinh (2 + Complex.log x) ≠ 0 ∧
      ComplexFunctions.coth (2 + Complex.log x) ∈ Complex.slitPlane := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := Complex.one_mem_slitPlane
  have h2 := ((Complex.hasDerivAt_log h1).continuousAt).const_add 2
  have hs := (Complex.continuous_sinh.continuousAt.comp h2).eventually_ne
    (by simpa using scaled_x_sample_sinh_ne)
  have hc : ContinuousAt (fun x : ℂ => ComplexFunctions.coth (2 + Complex.log x)) 1 := by
    unfold ComplexFunctions.coth
    exact (Complex.continuous_cosh.continuousAt.comp h2).div
      (Complex.continuous_sinh.continuousAt.comp h2) (by simpa using scaled_x_sample_sinh_ne)
  have hv : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds h1
  refine hv.and (hs.and (hc.eventually
    (Complex.isOpen_slitPlane.mem_nhds (Or.inl ?_))))
  simpa using scaled_x_sample_coth_re_pos

private theorem integral_coth_sample_old_cut : -1 ≤ (Complex.exp 4).re ∧ (Complex.exp 4).im = 0 := by
  have h : Complex.exp 4 = (Real.exp 4 : ℂ) := by
    simpa only [Complex.ofReal_ofNat] using (Complex.ofReal_exp (4 : ℝ)).symm
  rw [h, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by linarith [Real.exp_pos 4], rfl⟩

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder_instance :
    IntegralCutPointInstance rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting.offCutComplex.head! integralCothSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting]
    norm_num [integralCothSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [integral_coth_sample_near] with x hx
    integral_cut_point_values [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting]
    norm_num [integralCothSample]
    exact ⟨⟨Complex.slitPlane_ne_zero hx.1, hx.2.1⟩, Or.inl hx.2.2⟩
  · integral_cut_point_values [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting]
    norm_num [integralCothSample, neg_mul, Complex.one_cpow]
    exact integral_coth_sample_old_cut

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder_instance :
    IntegralCutPointInstance rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting.offCutComplex.head! integralCothSample 1 := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting]
    norm_num [integralCothSample, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [integral_coth_sample_near] with x hx
    integral_cut_point_values [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting]
    norm_num [integralCothSample]
    exact ⟨Or.inl hx.1, ⟨⟨Complex.slitPlane_ne_zero hx.1, hx.2.1⟩, Or.inl hx.2.2⟩⟩
  · integral_cut_point_values [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingIntegralOrder, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting]
    norm_num [integralCothSample, neg_mul, Complex.one_cpow]
    exact integral_coth_sample_old_cut

end OSR.Rubi
