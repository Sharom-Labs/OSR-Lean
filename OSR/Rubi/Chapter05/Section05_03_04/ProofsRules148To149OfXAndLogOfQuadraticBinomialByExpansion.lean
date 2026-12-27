module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules003To010AndUnreleasedRules150To151OfXPowerAndLinearPowerByParts
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ConjugateQuotient
import OSR.Toolkit.CutThinQuadratic
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantSum
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: `ln (f + c² f x²) arctan(c x)/x` over ℂ

`ln (f + c² f x²)` and `ln (1 - i c x) + ln (1 + i c x)` differ by a locally constant function off the branch cuts. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of `arctan w`, both logarithms are off theirs. -/
theorem Section05_03_04.one_add_and_sub_I_mul_mem_slitPlane {w : ℂ} (h : 1 + w ^ 2 ∈ Complex.slitPlane) :
    1 + Complex.I * w ∈ Complex.slitPlane ∧ 1 + -1 * Complex.I * w ∈ Complex.slitPlane := by
  obtain ⟨h1, h2⟩ := slitPlane_arctan_factors h
  exact ⟨h2, by rwa [show 1 + -1 * Complex.I * w = 1 + -(Complex.I * w) by ring]⟩

/-- `ln (f + c² f x²) - ln (1 - i w) - ln (1 + i w)` for `w = c x`. -/
theorem Section05_03_04.hasDerivAt_ln_quadratic_sub_ln_factors_zero {c f g t : ℂ} (hg : g = c ^ 2 * f) (h0 : f + g * t ^ 2 ∈ Complex.slitPlane)
    (h : 1 + (c * t) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Complex.log (f + g * v ^ 2) + -1 * Complex.log (1 + -1 * Complex.I * c * v) +
      -1 * Complex.log (1 + Complex.I * c * v)) 0 t := by
  obtain ⟨h1, h2⟩ := one_add_and_sub_I_mul_mem_slitPlane h
  rw [show 1 + -1 * Complex.I * (c * t) = 1 + -1 * Complex.I * c * t by ring] at h2
  rw [show 1 + Complex.I * (c * t) = 1 + Complex.I * c * t by ring] at h1
  have d0 := (((hasDerivAt_pow 2 t).const_mul g).const_add f).clog h0
  have d1 := (((hasDerivAt_id' t).const_mul (Complex.I * c)).const_add 1).clog h1
  have d2 := (((hasDerivAt_id' t).const_mul (-1 * Complex.I * c)).const_add 1).clog h2
  refine ((d0.fun_add (d2.const_mul (-1))).fun_add (d1.const_mul (-1))).congr_deriv ?_
  have n0 := Complex.slitPlane_ne_zero h0
  have n1 := Complex.slitPlane_ne_zero h1
  have n2 := Complex.slitPlane_ne_zero h2
  have n3 := Complex.slitPlane_ne_zero h
  have e : f + g * t ^ 2 = f * ((1 + Complex.I * c * t) * (1 + -1 * Complex.I * c * t)) := by
    rw [hg]
    linear_combination (c ^ 2 * t ^ 2 * f) * Complex.I_sq
  have f0 : f ≠ 0 := left_ne_zero_of_mul (e ▸ n0)
  rw [e, hg]
  push_cast
  generalize hu : 1 + Complex.I * c * t = u at *
  generalize hv : 1 + -1 * Complex.I * c * t = v at *
  field_simp
  linear_combination (Complex.I * c) * hv - (Complex.I * c) * hu + (2 * c ^ 2 * t) * Complex.I_sq

/-- `ln (f + c² f x²) - ln (c² x²) - ln (1 - i/w) - ln (1 + i/w)` for `w = c x`. -/
theorem Section05_03_04.hasDerivAt_ln_quadratic_sub_ln_inv_factors_zero {c f g t : ℂ} (hg : g = c ^ 2 * f) (h0 : f + g * t ^ 2 ∈ Complex.slitPlane)
    (h' : c ^ 2 * t ^ 2 ∈ Complex.slitPlane) (h : 1 + (c * t)⁻¹ ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => Complex.log (f + g * v ^ 2) + -1 * Complex.log (c ^ 2 * v ^ 2) +
      -1 * Complex.log (1 + -1 * Complex.I * (c * v)⁻¹) + -1 * Complex.log (1 + Complex.I * (c * v)⁻¹)) 0 t := by
  obtain ⟨h1, h2⟩ := one_add_and_sub_I_mul_mem_slitPlane h
  have q := Complex.slitPlane_ne_zero h'
  have c0 : c ≠ 0 := fun h => q (by simp [h])
  have t0 : t ≠ 0 := fun h => q (by simp [h])
  have hw := (hasDerivAt_const_mul_id c t).fun_inv (mul_ne_zero c0 t0)
  have d0 := (((hasDerivAt_pow 2 t).const_mul g).const_add f).clog h0
  have d3 := ((hasDerivAt_pow 2 t).const_mul (c ^ 2)).clog h'
  have d1 := ((hw.const_mul Complex.I).const_add 1).clog h1
  have d2 := ((hw.const_mul (-1 * Complex.I)).const_add 1).clog h2
  refine (((d0.fun_add (d3.const_mul (-1))).fun_add (d2.const_mul (-1))).fun_add (d1.const_mul (-1))).congr_deriv ?_
  have n0 := Complex.slitPlane_ne_zero h0
  have n1 := Complex.slitPlane_ne_zero h1
  have n2 := Complex.slitPlane_ne_zero h2
  have e : f + g * t ^ 2 = f * (c * t) ^ 2 * ((1 + Complex.I * (c * t)⁻¹) * (1 + -1 * Complex.I * (c * t)⁻¹)) := by
    rw [hg]
    field_simp
    linear_combination f * Complex.I_sq
  have f0 : f ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (e ▸ n0))
  rw [e, hg]
  push_cast
  have hu : (1 + Complex.I * (c * t)⁻¹) * (c * t) = c * t + Complex.I := by field_simp
  have hv : (1 + -1 * Complex.I * (c * t)⁻¹) * (c * t) = c * t - Complex.I := by field_simp; ring
  generalize 1 + Complex.I * (c * t)⁻¹ = u at *
  generalize 1 + -1 * Complex.I * (c * t)⁻¹ = v at *
  have hu' : u = (c * t + Complex.I) * (c * t)⁻¹ := by rw [← hu]; field_simp
  have hv' : v = (c * t - Complex.I) * (c * t)⁻¹ := by rw [← hv]; field_simp
  have m1 : c * t + Complex.I ≠ 0 := hu ▸ mul_ne_zero n1 (mul_ne_zero c0 t0)
  have m2 : c * t - Complex.I ≠ 0 := hv ▸ mul_ne_zero n2 (mul_ne_zero c0 t0)
  rw [hu', hv']
  field_simp
  ring

/-- `g ≠ 0` or `f > 0`, where `ln (f + g x²)` has a value. -/
theorem Section05_03_04.quadratic_coefficient_ne_zero_or_constant_pos {E : HeadInterpretation ℂ} {c f g t : ℂ} (hg : g = c ^ 2 * f) (h : f + g * t ^ 2 ≠ 0)
    (hc : c ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 f) : g ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 f :=
  hc.imp_left fun c0 => by
    rw [hg]
    exact mul_ne_zero (pow_ne_zero 2 c0) fun f0 => h (by rw [hg, f0]; ring)

/-- Off the branch cuts of the logarithm and the arctangent. -/
theorem rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion.heads rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_sum_of_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arctan _ env (by simp)) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) ?_ hF) fun E hE env hc t ht hcut => ?_
  · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    have ht := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF.self_of_nhds).1
    simp only [rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion] at hc ht
    read_rule at hc ht
    exact Section05_03_04.quadratic_coefficient_ne_zero_or_constant_pos hc.1 (t := t) (by tauto) hc.2
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion.heads) (by simp [rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_04Rule148LogOfQuadraticBinomialTimesArctanOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht hcut ⊢
    read_rule at hc ht hcut ⊢
    simp only [hi]
    obtain ⟨h1, h2⟩ := hcut
    obtain ⟨hg, -⟩ := hc
    obtain ⟨m1, m2⟩ := Section05_03_04.one_add_and_sub_I_mul_mem_slitPlane h2
    have hA : (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined (env "c" * t) := by tauto
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA m2
    have a1 : 1 + -1 * Complex.I * env "c" * t = 1 + -1 * Complex.I * (env "c" * t) := by ring
    have a2 : 1 + Complex.I * env "c" * t = 1 + Complex.I * (env "c" * t) := by ring
    refine ⟨fun n => if n = "I1" then fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f" + env "g" * v ^ 2) +
          -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * Complex.I * env "c" * v) +
            -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + Complex.I * env "c" * v)
        else if n = "I2" then fun _ => Complex.I * 2⁻¹ else fun _ => -1 * Complex.I * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
    · simp
      ring
    · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact Section05_03_04.hasDerivAt_ln_quadratic_sub_ln_factors_zero hg h1 h2, by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (Complex.I * (2 : ℂ)⁻¹), by rw [a1]; tauto⟩,
        by simpa using hasDerivAt_const t (-(Complex.I * (2 : ℂ)⁻¹)), by rw [a2]; tauto⟩
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, String.reduceEq, or_false, ite_false]
      rw [a1, a2]
      have two : ¬(2 : ℂ) = 0 := two_ne_zero
      tauto
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
      read_rule
      simp only [hi, a1, a2, e]
      ring

/-- Off the branch cuts of the two logarithms and the arctangent. -/
theorem rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion.heads rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_sum_of_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_cons (branchCutsAreThin_cons (fun env _ => Section05_03_04.branchCutsAreThin_arccot (by decide) env (by simp)) ?_) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) ?_ hF) fun E hE env hc t ht hcut => ?_
  · refine branchCutsAreThin_of_deriv fun env _ t ht => ?_
    have ht := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 (((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ht)).1
    simp only [rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion] at ht ⊢
    read_rule at ht ⊢
    have q0 : env "c" * t ≠ 0 := by tauto
    refine ⟨env "c" ^ 2 * (2 * t), ((hasDerivAt_pow 2 t).const_mul (env "c" ^ 2)).congr_deriv (by push_cast; ring), ?_⟩
    simpa [and_comm] using q0
  · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    have ht := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF.self_of_nhds).1
    simp only [rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion] at hc ht
    read_rule at hc ht
    exact Section05_03_04.quadratic_coefficient_ne_zero_or_constant_pos hc (t := t) (by tauto) (.inl (left_ne_zero_of_mul (b := t) (by tauto)))
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion.heads) (by simp [rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_04Rule149LogOfQuadraticBinomialTimesArccotOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht hcut ⊢
    read_rule at hc ht hcut ⊢
    simp only [hi]
    obtain ⟨h1, h3, h2⟩ := hcut
    obtain ⟨m1, m2⟩ := Section05_03_04.one_add_and_sub_I_mul_mem_slitPlane h2
    have hA : (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined (env "c" * t)⁻¹ := by tauto
    have h4 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (env "c" ^ 2 * t ^ 2) := Complex.slitPlane_ne_zero h3
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA m2
    refine ⟨fun n => if n = "I1" then fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f" + env "g" * v ^ 2) +
          -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (env "c" ^ 2 * v ^ 2) +
            -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * Complex.I * (env "c" * v)⁻¹) +
              -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + Complex.I * (env "c" * v)⁻¹)
        else if n = "I2" then fun _ => 1
        else if n = "I3" then fun _ => Complex.I * 2⁻¹ else fun _ => -1 * Complex.I * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
    · simp
      ring
    · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact Section05_03_04.hasDerivAt_ln_quadratic_sub_ln_inv_factors_zero hc h1 h3 h2, by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (1 : ℂ), by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (Complex.I * (2 : ℂ)⁻¹), by tauto⟩,
        by simpa using hasDerivAt_const t (-(Complex.I * (2 : ℂ)⁻¹)), by tauto⟩
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, String.reduceEq, or_false, ite_false]
      have two : ¬(2 : ℂ) = 0 := two_ne_zero
      tauto
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
      read_rule
      simp only [hi, e]
      ring

end OSR.Rubi
