module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules019To040OfExpOfArctanTimesXPowersOrOfLinear
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ExponentialPowerQuadratic
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rubi section 5.3.6: a constant or a locally constant factor taken out of the integral

The factors are quotients of powers of proportional bases.  Proofs17 has the forms over ℝ for `x < 0`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

theorem rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions
    rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting.body rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
      refine ⟨fun v => env "c" * (env "d")⁻¹, hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, v0, hU⟩, hA⟩ := hv
      obtain ⟨z0, dz⟩ := hc
      exact ⟨by simp [*], hasDerivAt_one_add_mul_div _ _ _, mul_ne_zero z0 (inv_ne_zero dz)⟩)
      fun env h0 hc v hv e he => by
        have L := InterpretationLaws.complexWithHeads E
        have hc := L.allConditionsHold_of_conditions hc
        have hv := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
        obtain rfl := List.mem_singleton.1 he
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        refine (and_congr_left' (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2).2 ?_
        simp only [rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting] at hc hv ⊢
        read_rule at hc hv ⊢
        obtain ⟨⟨hu, v0, hU⟩, hA⟩ := hv
        have dz := hc
        rw [h0]
        simp [*]) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads])
    rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting_branch_cuts_thin_complex fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule010FunctionTimesBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, t0, hU⟩, hA⟩, hsx, hsz⟩ := ht
  have dz := hc
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "c" * t * (env "d")⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "c" * v * (env "d")⁻¹) (hasDerivAt_one_add_mul_div _ _ _) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul (sX.inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dX : ∀ q, (PowerExtension.complexWithHeads E).powDefined t q := fun q => .inl hsx
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "c" * t * (env "d")⁻¹) q := fun q => .inl hsz
  have X0 := L.pow_ne (dX (env "p"))
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow v (env "p") * (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "c" * v * (env "d")⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_mul_pow_div_pow_eq_zero sX sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, *]
  · simp [-mul_inv_rev, -one_mul, *]
  · exact mul_ratio_cancel X0 Z0

theorem rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting.conditions
    rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting.body rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
      refine ⟨fun v => -(env "c" * (env "d")⁻¹ * (v ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, hU⟩, w0, hA⟩ := hv
      obtain ⟨z0, dz⟩ := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      exact ⟨by simp [*], hasDerivAt_one_add_div_mul _ _ v0, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero z0 (inv_ne_zero dz)) (inv_ne_zero (pow_ne_zero 2 v0)))⟩)
      fun env h0 hc v hv e he => by
        have L := InterpretationLaws.complexWithHeads E
        have hc := L.allConditionsHold_of_conditions hc
        have hv := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
        obtain rfl := List.mem_singleton.1 he
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        refine (and_congr_left' (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2).2 ?_
        simp only [rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting] at hc hv ⊢
        read_rule at hc hv ⊢
        obtain ⟨⟨hu, hU⟩, w0, hA⟩ := hv
        have dz := hc
        have v0 := right_ne_zero_of_mul w0
        have a0 := left_ne_zero_of_mul w0
        rw [h0]
        simp [*]) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting.heads])
    rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule051FunctionTimesLinearPowerTimesExpOfArccotRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, w0, hA⟩, hsx, hsz⟩ := ht
  have dz := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "c" * (env "d" * t)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "c" * (env "d" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul (sX.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp
      ring)
  have dX : ∀ q, (PowerExtension.complexWithHeads E).powDefined t q := fun q => .inl hsx
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "c" * (env "d" * t)⁻¹) q := fun q => .inl hsz
  have X0 := L.pow_ne (dX (env "p"))
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v) (env "p") * ((PowerExtension.complexWithHeads E).pow v (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "c" * (env "d" * v)⁻¹) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_mul_pow_eq_zero sX sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, *]
  · simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_mul_cancel X0 Z0

theorem rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.conditions
    rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.body rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "a" (branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
      refine ⟨fun v => 2 * env "a" ^ 2 * v, hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, q0, hU⟩, hA⟩ := hv
      have v0 : v ≠ 0 := fun h => q0 (by rw [h]; ring)
      exact ⟨hasDerivAt_const_add_mul_sq _ _ _, mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc.1)) v0⟩)
      fun env h0 _ v hv e he => by
        have L := InterpretationLaws.complexWithHeads E
        obtain rfl := List.mem_singleton.1 he
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        refine (and_congr_left' (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2).2 ?_
        read_rule
        rw [h0]
        simp) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting.heads])
    rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting_branch_cuts_thin_complex fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule036FunctionTimesBinomialPowerTimesExpOfArctanRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, hA⟩, hsx, hsz⟩ := ht
  have hd := hc
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "d" ≠ 0 := fun h => L.pow.ne_zero _ _ hU (by
    rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd, h]; ring)
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "a" ^ 2 * t ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "a" ^ 2 * v ^ 2) (hasDerivAt_const_add_mul_sq _ _ _) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).inv.mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      rw [show env "c" = env "a" ^ 2 * env "d" by linear_combination hd]
      field_simp
      ring)
  have dX : ∀ q, (PowerExtension.complexWithHeads E).powDefined t q := fun q => .inl hsx
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "a" ^ 2 * t ^ 2) q := fun q => .inl hsz
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow v (2 * env "p") * (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "a" ^ 2 * v ^ 2) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_mul_pow_div_pow_eq_zero sX sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · exact mul_ratio_cancel X0 Z0

theorem rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.conditions
    rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.body rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.offCutComplex :=
  branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "d" (branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
      refine ⟨fun v => -(env "d" * (env "c")⁻¹ * (v ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨v0, hU⟩, w0, hA⟩ := hv
      obtain ⟨z0, hp, hc0⟩ := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      exact ⟨by simp [*], hasDerivAt_one_add_div_mul _ _ v0, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero z0 (inv_ne_zero hc0)) (inv_ne_zero (pow_ne_zero 2 v0)))⟩)
      fun env h0 hc v hv e he => by
        have L := InterpretationLaws.complexWithHeads E
        have hc := L.allConditionsHold_of_conditions hc
        have hv := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
        obtain rfl := List.mem_singleton.1 he
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        refine (and_congr_left' (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2).2 ?_
        simp only [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting] at hc hv ⊢
        read_rule at hc hv ⊢
        obtain ⟨⟨v0, hU⟩, w0, hA⟩ := hv
        obtain ⟨hp, hc0⟩ := hc
        have v0 := right_ne_zero_of_mul w0
        have a0 := left_ne_zero_of_mul w0
        rw [h0]
        simp [*]

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.heads])
    rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨t0, hU⟩, w0, hA⟩, hsz⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "d" * (env "c" * t)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "d" * (env "c" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((HasLogarithmicDerivativeAt.const hc0 t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp)
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "d" * (env "c" * t)⁻¹) q := fun q => .inl hsz
  have X0 := t0
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "d" * (env "c" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_eq_zero sU sZ hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, *]
  · simp [-mul_inv_rev, -one_mul, *]
  · exact zero_add_div_mul_cancel_without_factor Z0

theorem rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.conditions
    rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.body rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.offCutComplex :=
  branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "d" (branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
      refine ⟨fun v => -(env "d" * (env "c")⁻¹ * (v ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, v0, hU⟩, w0, hA⟩ := hv
      obtain ⟨z0, hp, hc0⟩ := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      exact ⟨by simp [*], hasDerivAt_one_add_div_mul _ _ v0, neg_ne_zero.2 (mul_ne_zero (mul_ne_zero z0 (inv_ne_zero hc0)) (inv_ne_zero (pow_ne_zero 2 v0)))⟩)
      fun env h0 hc v hv e he => by
        have L := InterpretationLaws.complexWithHeads E
        have hc := L.allConditionsHold_of_conditions hc
        have hv := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
        obtain rfl := List.mem_singleton.1 he
        rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
        refine (and_congr_left' (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2).2 ?_
        simp only [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting] at hc hv ⊢
        read_rule at hc hv ⊢
        obtain ⟨⟨hu, v0, hU⟩, w0, hA⟩ := hv
        obtain ⟨hp, hc0⟩ := hc
        have v0 := right_ne_zero_of_mul w0
        have a0 := left_ne_zero_of_mul w0
        rw [h0]
        simp [*]

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads])
    rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, t0, hU⟩, w0, hA⟩, hsz⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "d" * (env "c" * t)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "d" * (env "c" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((HasLogarithmicDerivativeAt.const hc0 t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp)
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + env "d" * (env "c" * t)⁻¹) q := fun q => .inl hsz
  have X0 := t0
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + env "d" * (env "c" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_eq_zero sU sZ hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, *]
  · simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_cancel Z0

theorem rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.conditions
    rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.body rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
      refine ⟨fun v => -(2 * (1 * (env "a" ^ 2)⁻¹) * (v ^ 3)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, hU⟩, w0, hA⟩ := hv
      have hd := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      exact ⟨by simp [*], (hasDerivAt_const_add_div_sq 1 (1 * (env "a" ^ 2)⁻¹) v0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring), neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero one_ne_zero (inv_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0))))) (inv_ne_zero (pow_ne_zero 3 v0)))⟩) fun env hc t hF => ⟨fun _ => 1, .of_forall fun v => by
      read_rule
      exact ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting.heads])
    rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule066FunctionTimesQuadraticBinomialPowerTimesExpOfArccotRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, hU⟩, w0, hA⟩, hsx, hsz⟩ := ht
  have hd := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dz : env "d" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_const_add_div_sq 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v ^ 2) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul ((sX.mul sX).mul sZ)).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp
      ring)
  have dX : ∀ q, (PowerExtension.complexWithHeads E).powDefined t q := fun q => .inl hsx
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) q := fun q => .inl hsz
  have X0 := L.pow_ne (dX (2 * env "p"))
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * v ^ 2) (env "p") * ((PowerExtension.complexWithHeads E).pow v (2 * env "p") * ((PowerExtension.complexWithHeads E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p")))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_mul_pow_eq_zero sX sU sZ (dX _) hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_mul_cancel X0 Z0

theorem rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting.conditions
    rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting.body rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting.offCutComplex :=
  branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => by
      refine ⟨fun v => -(2 * (1 * (env "a" ^ 2)⁻¹) * (v ^ 3)⁻¹), hF.mono fun v hv => ?_⟩
      have hv := hv.1
      simp only [rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting] at hc hv
      read_rule at hc hv ⊢
      obtain ⟨⟨hu, q0, hU⟩, w0, hA⟩ := hv
      have hd := hc
      have v0 := right_ne_zero_of_mul w0
      have a0 := left_ne_zero_of_mul w0
      have v0 : v ≠ 0 := fun h => q0 (by rw [h]; ring)
      exact ⟨by simp [*], (hasDerivAt_const_add_div_sq 1 (1 * (env "a" ^ 2)⁻¹) v0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring), neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero one_ne_zero (inv_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0))))) (inv_ne_zero (pow_ne_zero 3 v0)))⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads])
    rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting_branch_cuts_thin_complex fun E hE env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, q0, hU⟩, w0, hA⟩, hsz⟩ := ht
  have hd := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "c" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero hsz
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_const_add_div_sq 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp)
  have dZ : ∀ q, (PowerExtension.complexWithHeads E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) q := fun q => .inl hsz
  have X0 := t0
  have Z0 := L.pow_ne (dZ (env "p"))
  refine ⟨fun _ => 0, fun v => (PowerExtension.complexWithHeads E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExtension.complexWithHeads E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_eq_zero sU sZ hU (dZ _) (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, *]
  · exact ratio_cancel Z0

theorem rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi05_03_06Rule054BinomialPowerTimesExpOfArccotRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨t0, hU⟩, w0, hA⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dZ : (PowerExtension.realWithHeads E).powDefined (1 + env "d" * (env "c" * t)⁻¹) (env "p") := (L.pow_const_mul_eq_mul_pow (PowerIdentities.realWithHeads E) (hp.imp_right id) hc0 (V := 1 + env "d" * (env "c" * t)⁻¹)
    (by field_simp) hU).2.1
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "d" * (env "c" * t)⁻¹ ≠ 0 := L.pow.ne_zero _ _ dZ
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "d" * (env "c" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((HasLogarithmicDerivativeAt.const hc0 t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp)
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExtension.realWithHeads E).pow (1 + env "d" * (env "c" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_eq_zero sU sZ hU dZ (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · exact zero_add_div_mul_cancel_without_factor Z0

theorem rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi05_03_06Rule056FunctionTimesBinomialPowerTimesExpOfArccotRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, t0, hU⟩, w0, hA⟩ := ht
  obtain ⟨hp, hc0⟩ := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have dZ : (PowerExtension.realWithHeads E).powDefined (1 + env "d" * (env "c" * t)⁻¹) (env "p") := (L.pow_const_mul_eq_mul_pow (PowerIdentities.realWithHeads E) (hp.imp_right id) hc0 (V := 1 + env "d" * (env "c" * t)⁻¹)
    (by field_simp) hU).2.1
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + env "d" * (env "c" * t)⁻¹ ≠ 0 := L.pow.ne_zero _ _ dZ
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + env "d" * (env "c" * v)⁻¹) (hasDerivAt_one_add_div_mul _ _ t0) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * v⁻¹) _ t := ((HasLogarithmicDerivativeAt.const hc0 t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      field_simp)
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow (env "c" + env "d" * v⁻¹) (env "p") * ((PowerExtension.realWithHeads E).pow (1 + env "d" * (env "c" * v)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_eq_zero sU sZ hU dZ (by ring), ?_, ?_, ?_⟩
  · simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · exact ratio_cancel Z0

theorem rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi05_03_06Rule071FunctionTimesBinomialPowerTimesExpOfArccotRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨hu, q0, hU⟩, w0, hA⟩ := ht
  have hd := hc
  have t0 := right_ne_zero_of_mul w0
  have a0 := left_ne_zero_of_mul w0
  have t0 : t ≠ 0 := fun h => q0 (by rw [h]; ring)
  have dz : env "c" ≠ 0 := by
    rw [hd]
    refine mul_ne_zero (pow_ne_zero 2 (left_ne_zero_of_mul w0)) fun h => L.pow.ne_zero _ _ hU ?_
    rw [hd, h]; ring
  have sX := hasLogarithmicDerivativeAt_id t0
  have z0 : 1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹ ≠ 0 := by positivity
  have sZ := HasLogarithmicDerivativeAt.of_deriv (f := fun v => 1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) ((hasDerivAt_const_add_div_sq 1 (1 * (env "a" ^ 2)⁻¹) t0).congr_of_eventuallyEq (.of_forall fun v => by simp only [mul_inv]; ring)) z0
  have sU : HasLogarithmicDerivativeAt (fun v => env "c" + env "d" * (v ^ 2)⁻¹) _ t := ((HasLogarithmicDerivativeAt.const dz t).mul sZ).congr
    ((eventually_ne_nhds t0).mono fun v v0 => by
      have a0 := left_ne_zero_of_mul w0
      rw [hd]
      field_simp)
  have dZ : (PowerExtension.realWithHeads E).powDefined (1 + 1 * (env "a" ^ 2 * t ^ 2)⁻¹) (env "p") := .inl (by positivity)
  have Z0 := L.pow_ne dZ
  refine ⟨fun _ => 0, fun v => (PowerExtension.realWithHeads E).pow (env "c" + env "d" * (v ^ 2)⁻¹) (env "p") * ((PowerExtension.realWithHeads E).pow (1 + 1 * (env "a" ^ 2 * v ^ 2)⁻¹) (env "p"))⁻¹, 0, fun v z => by ring, hasDerivAt_const _ _,
    L.hasDerivAt_pow_div_pow_eq_zero sU sZ hU dZ (by ring), ?_, ?_, ?_⟩
  · clear hc hd; simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · clear hc hd; simp [-mul_inv_rev, -one_mul, abs_defined_real, *]
  · exact ratio_cancel Z0

end OSR.Rubi
