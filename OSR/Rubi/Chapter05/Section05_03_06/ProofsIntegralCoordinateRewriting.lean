module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
public import OSR.Toolkit.IntegralCoordinateInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rewritings with the coordinate cut removed at integral order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
set_option linter.unusedSimpArgs false

private theorem integral_coordinate_mul_inv_cancel_three_factors {𝕜 : Type} [Field 𝕜] {x y z w u e : 𝕜} (hx : x ≠ 0) (hz : z ≠ 0) (hw : w ≠ 0) :
    0 + x * y * (z * w)⁻¹ * (u * x⁻¹ * z * w * e) = u * y * e := by field_simp; ring

/-- The coordinate cut is unnecessary at an integral order of the new coordinate power. -/
def rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower : CalculusRule :=
  { rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
    id := "integration.rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions
    offCutComplex := rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.offCutComplex.tail }

noncomputable def rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads : List HeadSemantics := rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads

theorem rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads, rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads) (by simp [rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads, rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  simp only [rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower, rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting, List.tail_cons, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, hA⟩, hsz⟩ := ht
  obtain ⟨hint, hd⟩ := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hsz
  replace X := X (env "n") _ rfl
  have eA : ∀ v : ℂ, 1 + -1 * Complex.I * env "a" * v = 1 + -(Complex.I * (env "a" * v)) := fun v => by ring
  have eB : ∀ v : ℂ, 1 + Complex.I * env "a" * v = 1 + Complex.I * (env "a" * v) := fun v => by ring
  have eZ : ∀ v : ℂ, 1 + env "a" ^ 2 * v ^ 2 = 1 + (env "a" * v) ^ 2 := fun v => by ring
  simp only [hi, eA, eB, eZ]
  have hZ : ∀ v : ℂ, HasDerivAt (fun v => 1 + (env "a" * v) ^ 2) (2 * env "a" ^ 2 * v) v := fun v =>
    (hasDerivAt_const_add_mul_sq 1 (env "a" ^ 2) v).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have sZ := HasLogarithmicDerivativeAt.of_deriv (hZ t) (Complex.slitPlane_ne_zero hsz)
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : (powerAwayFromLogCut E).powDefined t (2 * env "p") := .inr ⟨t0, hint⟩
  have X0 := L.pow_ne dX
  have Z0 := L.pow_ne (C.prod (env "p")).1
  have dφ := L.hasDerivAt_pow_mul_pow_div_pow_eq_zero sX sU sZ dX hU (C.prod (env "p")).1 (by ring)
  refine ⟨fun _ => 0, fun v => (powerAwayFromLogCut E).pow v (2 * env "p") * (powerAwayFromLogCut E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") *
    ((powerAwayFromLogCut E).pow (1 + -(Complex.I * (env "a" * v))) (env "p") * (powerAwayFromLogCut E).pow (1 + Complex.I * (env "a" * v)) (env "p"))⁻¹, 0,
    fun v z => by ring, hasDerivAt_const _ _, dφ.congr_of_eventuallyEq (hN.mono fun v hv => ?_), ?_, ?_, ?_⟩
  · simp only [((conjugatePowers_arctan E hv).1.prod _).2]
  · simp [hu, hi', dX, X0, C.left, C.right, hA]
  · simp [q0, hU, hi', dX, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _)]
  · have h1 := L.pow_ne (C.left (env "p"))
    have h2 := L.pow_ne (C.right (env "p"))
    exact integral_coordinate_mul_inv_cancel_three_factors X0 h1 h2

/-- The coordinate cut is unnecessary at an integral order of the new coordinate power. -/
def rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower : CalculusRule :=
  { rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting with
    id := "integration.rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower"
    conditions := .int (.app2 .mul (.int 2) (.var "p")) :: rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions
    offCutComplex := rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.offCutComplex.tail }

noncomputable def rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads : List HeadSemantics := rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads

theorem rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads, rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have hN := hF.mono fun v hv => hv.2
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads) (by simp [rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower.heads, rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complex_away_from_log_cut E
  simp only [rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower, rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting, List.tail_cons, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hN ⊢
  read_rule at hc ht hN ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, _⟩, hsz⟩ := ht
  obtain ⟨hint, hd⟩ := hc
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hsz
  replace X := X (env "n") _ rfl
  have eA : ∀ v : ℂ, 1 + -1 * Complex.I * env "a" * v = 1 + -(Complex.I * (env "a" * v)) := fun v => by ring
  have eB : ∀ v : ℂ, 1 + Complex.I * env "a" * v = 1 + Complex.I * (env "a" * v) := fun v => by ring
  have eZ : ∀ v : ℂ, 1 + env "a" ^ 2 * v ^ 2 = 1 + (env "a" * v) ^ 2 := fun v => by ring
  simp only [hi, eA, eB, eZ]
  have hZ : ∀ v : ℂ, HasDerivAt (fun v => 1 + (env "a" * v) ^ 2) (2 * env "a" ^ 2 * v) v := fun v =>
    (hasDerivAt_const_add_mul_sq 1 (env "a" ^ 2) v).congr_of_eventuallyEq (.of_forall fun v => by ring)
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have sZ := HasLogarithmicDerivativeAt.of_deriv (hZ t) (Complex.slitPlane_ne_zero hsz)
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : (powerAwayFromLogCut E).powDefined t (2 * env "p") := .inr ⟨t0, hint⟩
  have X0 := L.pow_ne dX
  have Z0 := L.pow_ne (C.prod (env "p")).1
  have dφ := L.hasDerivAt_pow_mul_pow_div_pow_eq_zero sX sU sZ dX hU (C.prod (env "p")).1 (by ring)
  have e1 := C.pow_product_mul_quotient_eq_div_right_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := Complex.I * env "n" * 2⁻¹ + env "p") (s := Complex.I * env "n") (by ring) (by ring)
  refine ⟨fun _ => 0, _, 0, fun v z => by rw [zero_add], hasDerivAt_const _ _, dφ, ?_, ?_, ?_⟩
  · simp [hu, hi', dX, X0, C.left, C.right, (C.prod _).1, L.pow_ne (C.right _)]
  · simp [q0, hU, dX, (C.prod _).1, Z0]
  · rw [X]
    have Y0 := L.pow_ne (C.right (Complex.I * env "n"))
    generalize (powerAwayFromLogCut E).pow t _ = x at *
    generalize (powerAwayFromLogCut E).pow (1 + (env "a" * t) ^ 2) (env "p") = z at *
    generalize (powerAwayFromLogCut E).pow (1 + (env "a" * t) ^ 2) _ = z2 at *
    generalize (powerAwayFromLogCut E).pow (_ + _ * _) _ = y
    generalize (powerAwayFromLogCut E).pow _ _ * ((powerAwayFromLogCut E).pow _ _)⁻¹ = e at *
    generalize (powerAwayFromLogCut E).pow _ _ = w at *
    rw [zero_add, show e = z⁻¹ * (z * e) by field_simp, e1]
    field_simp

noncomputable def coordinateRewritingEnv05_03 (_ : String) : ℂ := 1

theorem rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting.offCutComplex.head! coordinateRewritingEnv05_03 := by
  apply integral_retained_cut_point_of_near rfl (by analytic_power_expression)
  rotate_left 1
  · have hB : ContinuousAt (fun z : ℂ => 1 + (z ^ 2)⁻¹) (-1) := by
      fun_prop (disch := norm_num)
    have hB' := hB.eventually (Complex.isOpen_slitPlane.mem_nhds (show 1 + ((-1 : ℂ) ^ 2)⁻¹ ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [integral_coordinate_sample_near
      (f := fun z => 1 + z ^ 2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re]), hB'] with z ⟨hz, hs⟩ hb
    integral_cut_point_values [rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower, rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting]
    norm_num [coordinateRewritingEnv05_03, hz, Complex.cpow_natCast, Complex.cpow_intCast, intValue?_eq_some_iff]
    refine ⟨Or.inl ?_, ?_⟩
    · simpa [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, hz] using hb
    · simpa [Complex.mem_slitPlane_iff] using hs
  all_goals integral_cut_point_values [rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower, rubi05_03_06Version4_16Rule033FunctionTimesBinomialPowerTimesExpOfArctanRewriting]
  all_goals norm_num [coordinateRewritingEnv05_03, Complex.cpow_natCast, Complex.cpow_intCast, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

theorem rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower_instance :
    IntegralRetainedCutPoint rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting.offCutComplex.head! coordinateRewritingEnv05_03 := by
  apply integral_retained_cut_point_of_near rfl (by analytic_power_expression)
  rotate_left 1
  · have hB : ContinuousAt (fun z : ℂ => 1 + (z ^ 2)⁻¹) (-1) := by
      fun_prop (disch := norm_num)
    have hB' := hB.eventually (Complex.isOpen_slitPlane.mem_nhds (show 1 + ((-1 : ℂ) ^ 2)⁻¹ ∈ Complex.slitPlane by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [integral_coordinate_sample_near
      (f := fun z => 1 + z ^ 2) (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff, Complex.div_re]), hB'] with z ⟨hz, hs⟩ hb
    integral_cut_point_values [rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower, rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting]
    norm_num [coordinateRewritingEnv05_03, hz, Complex.cpow_natCast, Complex.cpow_intCast, intValue?_eq_some_iff]
    refine ⟨Or.inl ?_, ?_⟩
    · simpa [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.inv_im, hz] using hb
    · simpa [Complex.mem_slitPlane_iff] using hs
  all_goals integral_cut_point_values [rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewritingIntegralXPower, rubi05_03_06Rule035FunctionTimesBinomialPowerTimesExpOfArctanRewriting]
  all_goals norm_num [coordinateRewritingEnv05_03, Complex.cpow_natCast, Complex.cpow_intCast, intValue?_eq_some_iff]
  exact ⟨2, by norm_num⟩

end OSR.Rubi
