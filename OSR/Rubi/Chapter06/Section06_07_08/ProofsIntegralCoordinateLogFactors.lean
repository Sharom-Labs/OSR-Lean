module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.IntegralCoordinateInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules011To048ByRewriting
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.IntegralHyperbolicLogFactors
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section

/-! # Hyperbolic functions of a logarithm across the coordinate cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def logOrder : Expr := .app2 .mul (.var "b") (.var "d")

def integralHyperbolicLogOrders : List Condition :=
  [.int (.app2 .mul (.int 2) logOrder), .int (.app2 .mul logOrder (.var "p")),
    .or (.int logOrder) (.int (.var "p"))]

private theorem neg_integral_order {x : ℂ} (h : ∃ j : ℤ, x = j) : ∃ j : ℤ, -x = j := by
  obtain ⟨j, rfl⟩ := h
  exact ⟨-j, by push_cast; rfl⟩

private theorem integral_hyperbolic_log_orders {E : HeadInterpretation ℂ} {env : String → ℂ} (h :
    ∀ c ∈ integralHyperbolicLogOrders,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
    (∃ j : ℤ, 2 * (env "b" * env "d") = j) ∧ (∃ j : ℤ, env "b" * env "d" * env "p" = j) ∧
      ((∃ j : ℤ, env "b" * env "d" = j) ∨ ∃ j : ℤ, env "p" = j) := by
  simpa [integralHyperbolicLogOrders, logOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] using h

/-- Drop the cut of `x` at integral orders of the extracted powers, with the log jump cancelled.
The cut of the normalized base is retained. -/
def rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower : CalculusRule :=
  { rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower"
    conditions := integralHyperbolicLogOrders ++ rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.conditions
    offCutComplex := rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.offCutComplex.take 1 }

noncomputable def rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower.heads : List HeadSemantics := rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.heads

theorem rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower.heads rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower.heads, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting])
      (fun env h c hc => h c (List.mem_append_right _ hc)) (rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting_branch_cuts_thin_complex E)
  intro env hc t hF'
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  obtain ⟨h2k, hkp, hki⟩ := integral_hyperbolic_log_orders (fun c hm => hc c (List.mem_append_left _ hm))
  have hF := hF'.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1
  have hG := hF'.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  clear hF'
  simp [rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting, undefinedAtZerosOf, evalWithPowers_undefinedOnBranchCutsOf,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF hG ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  let C := Complex.exp (a * d) * (2 : ℂ)⁻¹
  let S (v : ℂ) := Complex.sinh (d * (a + b * Complex.log v))
  let W (v : ℂ) := 1 + -((v ^ (2 * b * d))⁻¹ * (Complex.exp (2 * a * d))⁻¹)
  have hWBase (v : ℂ) : W v = 1 + (-1 : ℂ) * (Complex.exp (2 * a * d) * v ^ (2 * (b * d)))⁻¹ := by
    simp only [W, neg_one_mul, neg_mul, one_mul, mul_inv, ← mul_assoc, mul_comm ((v ^ (2 * b * d))⁻¹)]
  have hC : C ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (by norm_num))
  have hz : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.1.1
  have hX : ∀ᶠ v in 𝓝 t, P.powDefined v (b * d * p) :=
    hz.mono fun v hv => .inr ⟨hv, hkp⟩
  have hW : ∀ᶠ v in 𝓝 t, W v ∈ Complex.slitPlane := hG.2
  have hw : ∀ᶠ v in 𝓝 t, P.powDefined (W v) p := hW.mono fun v hv => .inl hv
  have hS (v : ℂ) (hv : v ≠ 0) : S v = (C * v ^ (b * d) * W v) := by
    have h := hyperbolic_log_as_products (a := a) (b := b) (d := d) hv
    simpa only [S, hWBase, C, neg_one_mul, sub_eq_add_neg] using h.1
  have hκ : HasDerivAt (fun v : ℂ => (S v) ^ p * (v ^ (b * d * p) * (W v ^ p))⁻¹) 0 t := by
    rcases hki with hk | ⟨j, rfl⟩
    · have h2 : P.powDefined t (2 * (b * d)) := .inr ⟨hz.self_of_nhds, h2k⟩
      obtain ⟨l, hWD⟩ := logarithmic_derivative_hyperbolic_log_base (E := E) (a := a * d) (k := b * d)
        (ε := -1) h2 (Complex.slitPlane_ne_zero (by simpa only [hWBase, ← mul_assoc] using hW.self_of_nhds))
      have hSD : P.powDefined (C * t ^ (b * d) * W t) p := by
        rw [← hS t hz.self_of_nhds]
        exact hF.2.self_of_nhds
      have h := hasDerivAt_normalized_coordinate_product_zero hC (.inr ⟨hz.self_of_nhds, hk⟩)
        hX.self_of_nhds (hWD.congr (.of_forall fun v => by simpa only [← mul_assoc] using hWBase v)) hw.self_of_nhds hSD
      exact h.congr_of_eventuallyEq (hz.mono fun v hv => by dsimp only; rw [hS v hv])
    · refine (hasDerivAt_const t (C ^ j)).congr_of_eventuallyEq ?_
      filter_upwards [hz, hW] with v hv hwv
      rw [hS v hv]
      exact normalized_coordinate_product_at_int j hv (Complex.slitPlane_ne_zero hwv)
  have hv : ∀ᶠ v in 𝓝 t, P.pow (W v) p ≠ 0 := hw.mono fun v h => A.ne_zero _ _ h
  have hxv : ∀ᶠ v in 𝓝 t, P.pow v (b * d * p) ≠ 0 := hX.mono fun v h => A.ne_zero _ _ h
  refine ⟨⟨hX, hG.1, hw⟩, fun Φ hΦ => ⟨⟨hF, ⟨hX, hG.1, hw⟩, ?_⟩, ?_⟩⟩
  · exact (hxv.and hv).mono fun v hv => .inl hv
  have hX0 : t ^ (b * d * p) ≠ 0 := hxv.self_of_nhds
  have hW0 : W t ^ p ≠ 0 := hv.self_of_nhds
  refine ((hκ.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · change 0 * Φ "I1" t + S t ^ p * (t ^ (b * d * p) * W t ^ p)⁻¹ * (t ^ (b * d * p) * W t ^ p) = S t ^ p
    rw [zero_mul, zero_add, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hX0 hW0), mul_one]
  · change S v ^ p * ((W v ^ p)⁻¹ * (v ^ (b * d * p))⁻¹) * Φ "I1" v =
      S v ^ p * (v ^ (b * d * p) * W v ^ p)⁻¹ * Φ "I1" v
    rw [mul_inv, mul_comm (W v ^ p)⁻¹]

/-- Drop the cut of `x` at integral orders of the extracted powers, with the log jump cancelled.
The cut of the normalized base is retained. -/
def rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower : CalculusRule :=
  { rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower"
    conditions := integralHyperbolicLogOrders ++ rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.conditions
    offCutComplex := rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.offCutComplex.take 1 }

noncomputable def rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower.heads : List HeadSemantics := rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.heads

theorem rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower.heads rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower.heads, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · exact branchCutsAreThin_of_subset (by simp [rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting])
      (fun env h c hc => h c (List.mem_append_right _ hc)) (rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting_branch_cuts_thin_complex E)
  intro env hc t hF'
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have A := PowerAlgebraLaws.complex_with_heads E
  obtain ⟨h2k, hkp, hki⟩ := integral_hyperbolic_log_orders (fun c hm => hc c (List.mem_append_left _ hm))
  have hF := hF'.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).1
  have hG := hF'.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  clear hF'
  simp [rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting, undefinedAtZerosOf, evalWithPowers_undefinedOnBranchCutsOf,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hF hG ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "p" = p at *
  let C := Complex.exp (a * d) * (2 : ℂ)⁻¹
  let S (v : ℂ) := ComplexFunctions.sech (d * (a + b * Complex.log v))
  let W (v : ℂ) := 1 + Complex.exp (-(2 * a * d)) * v ^ (-(2 * b * d))
  have hWBase (v : ℂ) : W v = 1 + (1 : ℂ) * (Complex.exp (2 * a * d) * v ^ (2 * (b * d)))⁻¹ := by
    simp only [W, one_mul, Complex.exp_neg, Complex.cpow_neg, mul_inv, ← mul_assoc]
  have hC : C ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (by norm_num))
  have hz : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.1.1
  have hX : ∀ᶠ v in 𝓝 t, P.powDefined v (-(b * d * p)) :=
    hz.mono fun v hv => .inr ⟨hv, neg_integral_order hkp⟩
  have hW : ∀ᶠ v in 𝓝 t, W v ∈ Complex.slitPlane := hG.2
  have hw : ∀ᶠ v in 𝓝 t, P.powDefined (W v) p := hW.mono fun v hv => .inl hv
  have hS (v : ℂ) (hv : v ≠ 0) : S v = ((C * v ^ (b * d) * W v)⁻¹) := by
    have h := hyperbolic_log_as_products (a := a) (b := b) (d := d) hv
    simp only [S, ComplexFunctions.sech, one_div, hWBase, C, one_mul, ← h.2]
  have hκ : HasDerivAt (fun v : ℂ => (S v) ^ p * (W v ^ p) * (v ^ (-(b * d * p)))⁻¹) 0 t := by
    rcases hki with hk | ⟨j, rfl⟩
    · have h2 : P.powDefined t (2 * (b * d)) := .inr ⟨hz.self_of_nhds, h2k⟩
      obtain ⟨l, hWD⟩ := logarithmic_derivative_hyperbolic_log_base (E := E) (a := a * d) (k := b * d)
        (ε := 1) h2 (Complex.slitPlane_ne_zero (by simpa only [hWBase, ← mul_assoc] using hW.self_of_nhds))
      have hSD : P.powDefined ((C * t ^ (b * d) * W t)⁻¹) p := by
        rw [← hS t hz.self_of_nhds]
        exact hF.2.self_of_nhds
      have h := hasDerivAt_normalized_coordinate_reciprocal_zero hC (.inr ⟨hz.self_of_nhds, hk⟩)
        hX.self_of_nhds (hWD.congr (.of_forall fun v => by simpa only [← mul_assoc] using hWBase v)) hw.self_of_nhds hSD
      exact h.congr_of_eventuallyEq (hz.mono fun v hv => by dsimp only; rw [hS v hv])
    · refine (hasDerivAt_const t ((C ^ j)⁻¹)).congr_of_eventuallyEq ?_
      filter_upwards [hz, hW] with v hv hwv
      rw [hS v hv]
      exact normalized_coordinate_reciprocal_at_int j hC hv (Complex.slitPlane_ne_zero hwv)
  have hv : ∀ᶠ v in 𝓝 t, P.pow (W v) p ≠ 0 := hw.mono fun v h => A.ne_zero _ _ h
  have hxv : ∀ᶠ v in 𝓝 t, P.pow v (-(b * d * p)) ≠ 0 := hX.mono fun v h => A.ne_zero _ _ h
  refine ⟨⟨hX, ⟨hG.1, hw⟩, hv.mono fun v hv => .inl hv⟩,
    fun Φ hΦ => ⟨⟨⟨hF, hG.1, hw⟩, hX, hxv.mono fun v hv => .inl hv⟩, ?_⟩⟩
  refine (hκ.fun_mul hΦ).congr_deriv ?_
  change 0 * Φ "I1" t + (S t ^ p * W t ^ p * (t ^ (-(b * d * p)))⁻¹) *
    (t ^ (-(b * d * p)) * (W t ^ p)⁻¹) = S t ^ p
  have hX0 : t ^ (-(b * d * p)) ≠ 0 := hxv.self_of_nhds
  have hW0 : W t ^ p ≠ 0 := hv.self_of_nhds
  field_simp
  ring

noncomputable def integralHyperbolicLogEnv (s : String) : ℂ :=
  if s = "a" then Complex.log 2 else 1

private theorem exp_two_mul_log_sample : Complex.exp (2 * Complex.log 2) = 4 := by
  rw [two_mul, Complex.exp_add, Complex.exp_log (by norm_num)]
  norm_num

private theorem hyperbolic_log_sample_near (ε : ℂ) (h : 1 + ε * (4 : ℂ)⁻¹ ∈ Complex.slitPlane) :
    ∀ᶠ z in 𝓝 (-1 : ℂ), z ≠ 0 ∧ 1 + ε * (4 * z ^ 2)⁻¹ ∈ Complex.slitPlane := by
  have hW : ContinuousAt (fun z : ℂ => 1 + ε * (4 * z ^ 2)⁻¹) (-1) := by
    fun_prop (disch := norm_num)
  exact (continuous_id.continuousAt.eventually_ne (by norm_num)).and
    (hW.eventually (Complex.isOpen_slitPlane.mem_nhds (by simpa using h)))

theorem rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting.offCutComplex[1]! integralHyperbolicLogEnv := by
  apply integral_retained_cut_point_of_near rfl (by analytic_power_expression)
  rotate_left 1
  · filter_upwards [hyperbolic_log_sample_near (-1) (by norm_num [Complex.mem_slitPlane_iff, Complex.inv_re])] with z ⟨hz, hw⟩
    have hW := Complex.slitPlane_ne_zero hw
    have h := (hyperbolic_log_as_products (a := Complex.log 2) (b := 1) (d := 1) hz).1
    simp only [mul_one, one_mul, Complex.cpow_one, Complex.cpow_two, exp_two_mul_log_sample, sub_eq_add_neg] at h
    have h0 : Complex.sinh (Complex.log 2 + Complex.log z) ≠ 0 := by
      rw [h]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (by norm_num))) hz)
        (by simpa [neg_one_mul] using hW)
    integral_cut_point_values [rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting]
    norm_num [integralHyperbolicLogEnv, hz, ComplexFunctions.sech, h0, intValue?_eq_some_iff]
    exact .inr ⟨1, by norm_num⟩
  all_goals try simp only [rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting, integralHyperbolicLogOrders, logOrder, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
  all_goals integral_cut_point_values [rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule011PowerOfSinhOfLinearInLogRewriting]
  all_goals norm_num [integralHyperbolicLogEnv, integralHyperbolicLogOrders, logOrder, exp_two_mul_log_sample,
    Complex.exp_neg, Complex.cpow_natCast, Complex.cpow_neg, intValue?_eq_some_iff, Complex.inv_re]
  · exact ⟨2, by norm_num⟩
  · exact ⟨⟨2, by norm_num⟩, ⟨1, by norm_num⟩⟩

theorem rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting.offCutComplex[1]! integralHyperbolicLogEnv := by
  apply integral_retained_cut_point_of_near rfl (by analytic_power_expression)
  rotate_left 1
  · filter_upwards [hyperbolic_log_sample_near 1 (by norm_num [Complex.mem_slitPlane_iff, Complex.inv_re])] with z ⟨hz, hw⟩
    have hW := Complex.slitPlane_ne_zero hw
    have h := (hyperbolic_log_as_products (a := Complex.log 2) (b := 1) (d := 1) hz).2
    simp only [mul_one, one_mul, Complex.cpow_one, Complex.cpow_two, exp_two_mul_log_sample, sub_eq_add_neg] at h
    have h0 : Complex.cosh (Complex.log 2 + Complex.log z) ≠ 0 := by
      rw [h]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (inv_ne_zero (by norm_num))) hz)
        (by simpa [neg_one_mul] using hW)
    integral_cut_point_values [rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting]
    norm_num [integralHyperbolicLogEnv, hz, ComplexFunctions.sech, h0, intValue?_eq_some_iff]
    exact .inr ⟨1, by norm_num⟩
  all_goals try simp only [rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting, integralHyperbolicLogOrders, logOrder, List.cons_append, List.nil_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
  all_goals integral_cut_point_values [rubi06_07_08Rule041PowerOfSechOfLinearInLogRewritingIntegralXPower, rubi06_07_08Rule041PowerOfSechOfLinearInLogRewriting]
  all_goals norm_num [integralHyperbolicLogEnv, integralHyperbolicLogOrders, logOrder, exp_two_mul_log_sample,
    Complex.exp_neg, Complex.cpow_natCast, Complex.cpow_neg, intValue?_eq_some_iff, Complex.inv_re]
  · exact ⟨-2, by norm_num⟩
  · exact ⟨⟨2, by norm_num⟩, ⟨1, by norm_num⟩⟩

end OSR.Rubi
