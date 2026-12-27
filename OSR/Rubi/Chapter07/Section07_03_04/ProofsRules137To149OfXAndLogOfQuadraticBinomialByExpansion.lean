module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules128To149WithLogarithmsAndGeneralForms
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.FactorSlope
public import OSR.Toolkit.LinearCombinationFunctions
public import OSR.Toolkit.PowerIdentities
import OSR.Rubi.Chapter07.Section07_03_04.ProofsRules128To152OfXByExpansion -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.CutThinQuadratic
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantSum
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: products of logarithms and inverse hyperbolic tangents over ℂ

`arctanh(w) = (ln(1 + w) - ln(1 - w))/2`, and `ln(f - c² f x²)` and `ln(1 - c x) + ln(1 + c x)` differ by a locally constant
function off the branch cuts. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `arctanh(1/u)` and `arctanh(u)` are never equal: they differ by `±i π/2`. -/
theorem Section07_03_04.arctanh_inv_sub_arctanh_ne_zero {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (F : InverseFunctionLawsNearPoint I P) (J : PowerIdentities I P) {u : 𝕜}
    (u0 : u ≠ 0) (h1 : I.fnDefined .arctanh u⁻¹) (h2 : I.fnDefined .arctanh u) : I.fn .arctanh u⁻¹ + -1 * I.fn .arctanh u ≠ 0 := by
  have L := F.toInterpretationLaws
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have p1 : ∀ z, P.pow z 1 = z := fun z => by simpa using L.pow.pow_int z 1
  have key : ∀ w, I.fnDefined .arctanh w → 1 + w ≠ 0 ∧ 1 + -w ≠ 0 ∧ I.exp (2 * I.fn .arctanh w) = (1 + w) * (1 + -w)⁻¹ := fun w h => by
    obtain ⟨C, X⟩ := conjugatePowers_arctanh F J h
    have h3 := X 2
    rw [mul_inv_cancel₀ two, p1, p1] at h3
    exact ⟨L.pow.ne_zero _ _ (C.left 1), L.pow.ne_zero _ _ (C.right 1), h3⟩
  obtain ⟨a1, a2, a3⟩ := key _ h1
  obtain ⟨b1, b2, b3⟩ := key _ h2
  intro h
  have e : I.fn .arctanh u⁻¹ = I.fn .arctanh u := by linear_combination h
  rw [e, b3] at a3
  have a4 : 1 + -u⁻¹ = (u - 1) * u⁻¹ := by field_simp; ring
  have a5 : u - 1 ≠ 0 := left_ne_zero_of_mul (a4 ▸ a2)
  have a6 : 1 + u⁻¹ = (1 + u) * u⁻¹ := by field_simp; ring
  rw [a4, a6, mul_inv, inv_inv, mul_assoc (1 + u), mul_comm u⁻¹, mul_assoc, mul_inv_cancel₀ u0, mul_one] at a3
  have a7 := mul_left_cancel₀ b1 a3
  have a8 := inv_injective a7
  exact two (by
    have h9 : u = 1 := by
      have : 2 * (u - 1) = 0 := by linear_combination -a8
      linear_combination (mul_eq_zero.1 this).resolve_left two
    exact absurd (sub_eq_zero.2 h9) a5)

/-- The derivative of the result of rule 137. -/
theorem Section07_03_04.hasDerivAt_log_sub_log_div_sub {𝕜 : Type} [NontriviallyNormedField 𝕜] {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn g S)
    {V W : 𝕜 → 𝕜} {a b c d e t : 𝕜} (he : e = -(c ^ 2 * d)) (b0 : ¬b = 0) (c0 : ¬c = 0) (u0 : ¬1 + -1 * c ^ 2 * t ^ 2 = 0) (d0 : ¬d = 0)
    (hV : HasDerivAt V (c * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t) (hW : HasDerivAt W (c * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t)
    (s1 : S (a + b * V t)) (s2 : S (a + b * W t)) (hs : V t + -1 * W t ≠ 0) :
    HasDerivAt (fun v => (-1 * g (a + b * V v) + g (a + b * W v)) * (b ^ 2 * c * d * (V v + -1 * W v))⁻¹)
      ((d + e * t ^ 2) * (a + b * V t) * (a + b * W t))⁻¹ t := by
  have y1 := G.ne _ s1
  have y2 := G.ne _ s2
  have hS : HasDerivAt (fun v => V v + -1 * W v) 0 t := (hV.fun_add (hW.const_mul (-1))).congr_deriv (by ring)
  have k0 : b ^ 2 * c * d ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) c0) d0
  have hd := (hS.const_mul (b ^ 2 * c * d)).fun_inv (mul_ne_zero k0 hs)
  have hn := ((G.comp ((hV.const_mul b).const_add a) s1).const_mul (-1)).fun_add (G.comp ((hW.const_mul b).const_add a) s2)
  refine (hn.fun_mul hd).congr_deriv ?_
  rw [he, show d + -(c ^ 2 * d) * t ^ 2 = d * (1 + -1 * c ^ 2 * t ^ 2) by ring]
  clear hn hd hS hV hW s1 s2
  generalize V t = p at *
  generalize W t = q at *
  generalize 1 + -1 * c ^ 2 * t ^ 2 = u at *
  generalize hy : a + b * p = y at *
  generalize hz : a + b * q = z at *
  have e1 : b * (p + -1 * q) = y - z := by rw [← hy, ← hz]; ring
  have h3 : y - z ≠ 0 := e1 ▸ mul_ne_zero b0 hs
  have e2 : b ^ 2 * c * d * (p + -1 * q) = b * c * d * (y - z) := by rw [← e1]; ring
  rw [e2]
  simp only [mul_zero, neg_zero, zero_div, add_zero]
  field_simp
  ring

/-- Off the branch cuts of the logarithms in the result. -/
theorem rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm.heads rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm.heads]) (fun E _ =>
    branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_deriv fun env hc t ht => ?_) fun env hc t hF => ?_) fun E _ env hc t hF => ?_
  · have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm] at hc ht ⊢
    read_rule at hc ht ⊢
    have hA : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul (b := t) (by tauto)
    obtain ⟨u0, hW⟩ := hasDerivAt_arctanh_scale ic hA
    exact ⟨_, hA, (hW.const_mul (env "b")).const_add (env "a"), mul_ne_zero hc.2 (mul_ne_zero c0 (inv_ne_zero u0))⟩
  · have ic := InverseFunctionDerivativeLaws.complex_with_heads E
    simp only [rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    refine ⟨fun v => env "b" * (env "c" * (1 + -1 * env "c" ^ 2 * v ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
    have q0 : ¬env "c" * v = 0 := by tauto
    have hA : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * v)⁻¹ := by tauto
    obtain ⟨u0, hW⟩ := hasDerivAt_arccoth_scale ic q0 hA
    exact ⟨⟨q0, hA⟩, (hW.const_mul (env "b")).const_add (env "a"), mul_ne_zero hc.2 (mul_ne_zero (left_ne_zero_of_mul q0) (inv_ne_zero u0))⟩
  · have ic := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
    simp only [rubi07_03_04Rule137OneOverProductOfQuadraticBinomialAndLinearInArccothAndLinearInArctanhClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨he', b0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near : ∀ᶠ v in 𝓝 t, ¬env "c" * v = 0 ∧ (complexAwayFromLogCut E).fnDefined .arctanh (env "c" * v)⁻¹ ∧ (complexAwayFromLogCut E).fnDefined .arctanh (env "c" * v) ∧
        ¬env "d" = 0 ∧ env "a" + env "b" * (complexAwayFromLogCut E).fn .arctanh (env "c" * v)⁻¹ ∈ Complex.slitPlane ∧
          env "a" + env "b" * (complexAwayFromLogCut E).fn .arctanh (env "c" * v) ∈ Complex.slitPlane := hF.mono fun v hv => by
      have h1 : ¬(env "d" + env "e" * v ^ 2) * (env "a" + env "b" * (complexAwayFromLogCut E).fn .arctanh (env "c" * v)⁻¹) *
        (env "a" + env "b" * (complexAwayFromLogCut E).fn .arctanh (env "c" * v)) = 0 := by tauto
      have h2 : ¬env "d" = 0 := fun h => left_ne_zero_of_mul (left_ne_zero_of_mul h1) (by rw [he, h]; ring)
      tauto
    have ne : ∀ v, ¬env "c" * v = 0 → (complexAwayFromLogCut E).fnDefined .arctanh (env "c" * v)⁻¹ → (complexAwayFromLogCut E).fnDefined .arctanh (env "c" * v) →
        (complexAwayFromLogCut E).fn .arctanh (env "c" * v)⁻¹ + -1 * (complexAwayFromLogCut E).fn .arctanh (env "c" * v) ≠ 0 := fun v h1 h2 h3 =>
      Section07_03_04.arctanh_inv_sub_arctanh_ne_zero (.complexWithHeads E) (.complexWithHeads E) h1 h2 h3
    obtain ⟨q0, h1, h2, d0, s1, s2⟩ := near.self_of_nhds
    obtain ⟨u0, hW⟩ := hasDerivAt_arctanh_scale ic h2
    refine ⟨_, _, Section07_03_04.hasDerivAt_log_sub_log_div_sub (IsLogarithmOn.complex_away_from_log_cut E) he b0 (left_ne_zero_of_mul q0) u0 d0 (hasDerivAt_arccoth_scale ic q0 h1).2 hW s1 s2
      (ne t q0 h1 h2), by ring, near.mono fun v hv => ⟨?_, rfl⟩⟩
    obtain ⟨q0, h1, h2, d0, s1, s2⟩ := hv
    have k0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 b0) (left_ne_zero_of_mul q0)) d0) (ne v q0 h1 h2)
    have s3 : (complexAwayFromLogCut E).lnDefined (env "a" + env "b" * (complexAwayFromLogCut E).fn .arctanh (env "c" * v)⁻¹) := s1
    have s4 : (complexAwayFromLogCut E).lnDefined (env "a" + env "b" * (complexAwayFromLogCut E).fn .arctanh (env "c" * v)) := s2
    tauto

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

theorem Section07_03_04.hasLogarithmicDerivativeAt_quadratic_binomial_of_factors {c f g t : 𝕜} (hg : g = -(c ^ 2 * f)) (h : ¬f + g * t ^ 2 = 0) :
    ¬1 + c * t = 0 ∧ ¬1 + -1 * c * t = 0 ∧
      HasLogarithmicDerivativeAt (fun v => f + g * v ^ 2) (c * (1 + c * t)⁻¹ + -1 * c * (1 + -1 * c * t)⁻¹) t := by
  have e : f + g * t ^ 2 = f * ((1 + c * t) * (1 + -1 * c * t)) := by rw [hg]; ring
  have f0 : f ≠ 0 := left_ne_zero_of_mul (e ▸ h)
  have h1 := left_ne_zero_of_mul (right_ne_zero_of_mul (e ▸ h))
  have h2 := right_ne_zero_of_mul (right_ne_zero_of_mul (e ▸ h))
  refine ⟨h1, h2, (((HasLogarithmicDerivativeAt.const f0 t).mul (hasLogarithmicDerivativeAt_linear h1)).mul (hasLogarithmicDerivativeAt_linear h2)).congr (.of_forall fun v => ?_) |>.congr_logarithmic_derivative (by ring)⟩
  rw [hg]
  ring

theorem Section07_03_04.hasLogarithmicDerivativeAt_one_add_mul_inv {σ c t : 𝕜} (q0 : ¬c * t = 0) (h : ¬1 + σ * (c * t)⁻¹ = 0) :
    HasLogarithmicDerivativeAt (fun v => 1 + σ * (c * v)⁻¹) (-(σ * (t * (c * t + σ))⁻¹)) t := by
  have c0 := left_ne_zero_of_mul q0
  have t0 := right_ne_zero_of_mul q0
  have e : 1 + σ * (c * t)⁻¹ = (c * t + σ) * (c * t)⁻¹ := by field_simp
  have h3 : c * t + σ ≠ 0 := left_ne_zero_of_mul (e ▸ h)
  have hw : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine ⟨h, (((hw.fun_inv q0).const_mul σ).const_add 1).congr_deriv ?_⟩
  beta_reduce
  rw [e]
  field_simp
end

/-- `ln (f + g x²) - ln (1 - c x) - ln (1 + c x)` for `g = -c² f`, for a function `ln` with the derivative `1/x`. -/
theorem Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_factors_zero {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {ln : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : IsLogarithmOn ln S)
    {c f g t : 𝕜} (hg : g = -(c ^ 2 * f)) (h0 : S (f + g * t ^ 2)) (h1 : S (1 + c * t)) (h2 : S (1 + -1 * c * t)) :
    HasDerivAt (fun v => ln (f + g * v ^ 2) + -1 * ln (1 + -1 * c * v) + -1 * ln (1 + c * v)) 0 t := by
  obtain ⟨n1, n2, s⟩ := hasLogarithmicDerivativeAt_quadratic_binomial_of_factors hg (G.ne _ h0)
  exact (((G.hasDerivAt_comp_of_hasLogarithmicDerivativeAt s h0).fun_add ((G.hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear n2) h2).const_mul (-1))).fun_add
    ((G.hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_linear n1) h1).const_mul (-1))).congr_deriv (by ring)

/-- `ln (f + g x²) - ln (1 - c x) - ln (1 + c x)` for `g = -c² f`. -/
theorem Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_factors_zero_complex (E : HeadInterpretation ℂ) {c f g t : ℂ} (hg : g = -(c ^ 2 * f)) (h0 : f + g * t ^ 2 ∈ Complex.slitPlane)
    (h1 : 1 + c * t ∈ Complex.slitPlane) (h2 : 1 + -1 * c * t ∈ Complex.slitPlane) :
    HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln (f + g * v ^ 2) + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * c * v) +
      -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + c * v)) 0 t := by
  exact hasDerivAt_ln_quadratic_sub_ln_factors_zero (.complex_ln_slitPlane E) hg h0 h1 h2

/-- `ln (f + g x²) - ln (-c² x²) - ln (1 - 1/(c x)) - ln (1 + 1/(c x))` for `g = -c² f`. -/
theorem Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_inv_factors_zero_complex (E : HeadInterpretation ℂ) {c f g t : ℂ} (hg : g = -(c ^ 2 * f)) (q0 : ¬c * t = 0) (h0 : f + g * t ^ 2 ∈ Complex.slitPlane)
    (h3 : -1 * c ^ 2 * t ^ 2 ∈ Complex.slitPlane) (h1 : 1 + 1 * (c * t)⁻¹ ∈ Complex.slitPlane) (h2 : 1 + -1 * 1 * (c * t)⁻¹ ∈ Complex.slitPlane) :
    HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln (f + g * v ^ 2) + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (-1 * c ^ 2 * v ^ 2) +
      -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * 1 * (c * v)⁻¹) + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + 1 * (c * v)⁻¹)) 0 t := by
  have G := IsLogarithmOn.complex_ln_slitPlane E
  obtain ⟨n1, n2, s⟩ := hasLogarithmicDerivativeAt_quadratic_binomial_of_factors hg (Complex.slitPlane_ne_zero h0)
  have c0 := left_ne_zero_of_mul q0
  have t0 := right_ne_zero_of_mul q0
  have s3 : HasLogarithmicDerivativeAt (fun v => -1 * c ^ 2 * v ^ 2) (2 * t⁻¹) t :=
    ⟨Complex.slitPlane_ne_zero h3, ((hasDerivAt_pow 2 t).const_mul (-1 * c ^ 2)).congr_deriv (by push_cast; field_simp)⟩
  refine ((((G.hasDerivAt_comp_of_hasLogarithmicDerivativeAt s h0).fun_add ((G.hasDerivAt_comp_of_hasLogarithmicDerivativeAt s3 h3).const_mul (-1))).fun_add
    ((G.hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_one_add_mul_inv q0 (Complex.slitPlane_ne_zero h2)) h2).const_mul (-1))).fun_add
      ((G.hasDerivAt_comp_of_hasLogarithmicDerivativeAt (hasLogarithmicDerivativeAt_one_add_mul_inv q0 (Complex.slitPlane_ne_zero h1)) h1).const_mul (-1))).congr_deriv ?_
  have m1 : c * t + 1 ≠ 0 := fun h => n1 (by linear_combination h)
  have m2 : c * t + -1 ≠ 0 := fun h => n2 (by linear_combination -h)
  have e1 : (1 + -1 * c * t)⁻¹ = -(c * t + -1)⁻¹ := by rw [← inv_neg]; congr 1; ring
  rw [e1, add_comm (1 : ℂ) (c * t), show c * t + -1 * 1 = c * t + -1 by ring]
  field_simp
  ring

/-- `g ≠ 0` or `f > 0`, where `ln (f + g x²)` has a value. -/
theorem Section07_03_04.quadratic_coefficient_ne_zero_or_constant_pos {E : HeadInterpretation ℂ} {c f g t : ℂ} (hg : g = -(c ^ 2 * f)) (h : f + g * t ^ 2 ≠ 0)
    (hc : c ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 f) : g ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 f :=
  hc.imp_left fun c0 => by
    rw [hg]
    exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) fun f0 => h (by rw [hg, f0]; ring))

/-- A result that is a sum of its integrals with locally constant factors, over ℝ. -/
theorem Section07_03_04.reduction_holds_real_of_sum_of_integrals {E : HeadInterpretation ℝ} {x : String} {F G : Expr} {Is : List (String × Expr)} {cs : List Condition}
    (h : ∀ env : String → ℝ, AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env cs → ∀ t : ℝ,
      TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env x t) F →
      ∃ φ : String → ℝ → ℝ,
        (∀ (Φ : String → ℝ → ℝ) v, exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (assignmentWithIntegralValues env (Is.map (·.1)) Φ x v) G =
          (Is.map fun i => φ i.1 v * Φ i.1 v).sum) ∧
        (∀ i ∈ Is, HasDerivAt (φ i.1) 0 t ∧ TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env x t) i.2) ∧
        (∀ Φ : String → ℝ → ℝ, TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (assignmentWithIntegralValues env (Is.map (·.1)) Φ x t) G) ∧
        (Is.map fun i => φ i.1 t * exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env x t) i.2).sum =
          exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env x t) F) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) x cs F G Is := fun env hc t hF => by
  have L := InterpretationLaws.realWithHeads E
  have h1 := hF.mono fun v hv => h env (L.allConditionsHold_of_conditions hc) v ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
  refine ⟨fun i hi => h1.mono fun v ⟨_, _, h2, _⟩ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (h2 i hi).2, fun Φ hΦ =>
    ⟨h1.mono fun v ⟨_, _, _, h2, _⟩ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (h2 Φ), ?_⟩⟩
  obtain ⟨φ, e, h2, -, h3⟩ := h1.self_of_nhds
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, e]
  rw [← h3]
  exact hasDerivAt_sum_locally_constant (w := fun H => exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
    (Function.update env x t) H) _ fun i hi => ⟨(h2 i hi).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ hΦ i hi⟩

theorem rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01 .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01.heads], fun E _ => Section07_03_04.reduction_holds_real_of_sum_of_integrals fun env hc t ht => ?_⟩
  have G : IsLogarithmOn (FieldInterpretation.real.withHeadInterpretation E).ln (· > 0) := ⟨fun _ h => ne_of_gt h, fun _ h => Real.hasDerivAt_log (ne_of_gt h)⟩
  simp only [rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht ⊢
  read_rule at hc ht ⊢
  have hcut : env "f" + env "g" * t ^ 2 > 0 := ht.1.1
  have hA : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
  have m1 : 1 + env "c" * t > 0 := by have := hA.1; linarith
  have m2 : 1 + -1 * env "c" * t > 0 := by have := hA.2; linarith
  have l1 := (show (FieldInterpretation.real.withHeadInterpretation E).lnDefined _ from m1)
  have l2 := (show (FieldInterpretation.real.withHeadInterpretation E).lnDefined _ from m2)
  have e := (InverseFunctionValueLaws.real_with_heads E).arctanh_ln _ hA
  replace e := e.2.2
  rw [show 1 + -(env "c" * t) = 1 + -1 * env "c" * t by ring] at e
  refine ⟨fun n => if n = "I1" then fun v => (FieldInterpretation.real.withHeadInterpretation E).ln (env "f" + env "g" * v ^ 2) +
        -1 * (FieldInterpretation.real.withHeadInterpretation E).ln (1 + -1 * env "c" * v) + -1 * (FieldInterpretation.real.withHeadInterpretation E).ln (1 + env "c" * v)
      else if n = "I2" then fun _ => -1 * 1 * 2⁻¹ else fun _ => 1 * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
  · simp
    ring
  · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_factors_zero G (by linear_combination hc.1) hcut m1 m2, by tauto⟩,
      ⟨by simpa using hasDerivAt_const t (-(2 : ℝ)⁻¹), by tauto⟩, by simpa using hasDerivAt_const t ((2 : ℝ)⁻¹), by tauto⟩
  · have two : ¬(2 : ℝ) = 0 := two_ne_zero
    tauto
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
    read_rule
    rw [e]
    ring

theorem rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion.heads rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion.heads], fun E _ => Section07_03_04.reduction_holds_real_of_sum_of_integrals fun env hc t ht => ?_⟩
  have G : IsLogarithmOn (FieldInterpretation.real.withHeadInterpretation E).ln (· > 0) := ⟨fun _ h => ne_of_gt h, fun _ h => Real.hasDerivAt_log (ne_of_gt h)⟩
  simp only [rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht ⊢
  read_rule at hc ht ⊢
  have hcut : env "f" + env "g" * t ^ 2 > 0 := ht.1.1
  have hA : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
  have m1 : 1 + env "c" * t > 0 := by have := hA.1; linarith
  have m2 : 1 + -1 * env "c" * t > 0 := by have := hA.2; linarith
  have l1 := (show (FieldInterpretation.real.withHeadInterpretation E).lnDefined _ from m1)
  have l2 := (show (FieldInterpretation.real.withHeadInterpretation E).lnDefined _ from m2)
  have e := (InverseFunctionValueLaws.real_with_heads E).arctanh_ln _ hA
  replace e := e.2.2
  rw [show 1 + -(env "c" * t) = 1 + -1 * env "c" * t by ring] at e
  refine ⟨fun n => if n = "I1" then fun v => (FieldInterpretation.real.withHeadInterpretation E).ln (env "f" + env "g" * v ^ 2) +
        -1 * (FieldInterpretation.real.withHeadInterpretation E).ln (1 + -1 * env "c" * v) + -1 * (FieldInterpretation.real.withHeadInterpretation E).ln (1 + env "c" * v)
      else if n = "I2" then fun _ => -1 * 1 * 2⁻¹ else fun _ => 1 * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
  · simp
    ring
  · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_factors_zero G (by linear_combination hc.1) hcut m1 m2, by tauto⟩,
      ⟨by simpa using hasDerivAt_const t (-(2 : ℝ)⁻¹), by tauto⟩, by simpa using hasDerivAt_const t ((2 : ℝ)⁻¹), by tauto⟩
  · have two : ¬(2 : ℝ) = 0 := two_ne_zero
    tauto
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
    read_rule
    rw [e]
    ring

/-- Off the branch cut of the logarithm in the integrand. -/
theorem rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_sum_of_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) ?_ hF) fun E _ env hc t ht hcut => ?_
  · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    have ht := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
    simp only [rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01] at hc ht
    read_rule at hc ht
    exact Section07_03_04.quadratic_coefficient_ne_zero_or_constant_pos (by linear_combination hc.1) (t := t) (by tauto) hc.2
  · simp only [rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht hcut ⊢
    read_rule at hc ht hcut ⊢
    have hA : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    have m1 : 1 + env "c" * t ∈ Complex.slitPlane := hA.1
    have m2 : 1 + -1 * env "c" * t ∈ Complex.slitPlane := by
      have := hA.2
      rwa [show 1 - env "c" * t = 1 + -1 * env "c" * t by ring] at this
    have l1 := ln_defined_of_mem_slitPlane E m1
    have l2 := ln_defined_of_mem_slitPlane E m2
    have e := (InverseFunctionValueLaws.complexWithHeads E).arctanh_ln _ hA
    replace e := e.2.2
    rw [show 1 + -(env "c" * t) = 1 + -1 * env "c" * t by ring] at e
    refine ⟨fun n => if n = "I1" then fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f" + env "g" * v ^ 2) +
          -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * env "c" * v) + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + env "c" * v)
        else if n = "I2" then fun _ => -1 * 1 * 2⁻¹ else fun _ => 1 * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
    · simp
      ring
    · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_factors_zero_complex E (by linear_combination hc.1) hcut m1 m2, by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (-(2 : ℂ)⁻¹), by tauto⟩, by simpa using hasDerivAt_const t ((2 : ℂ)⁻¹), by tauto⟩
    · have two : ¬(2 : ℂ) = 0 := two_ne_zero
      tauto
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
      read_rule
      rw [e]
      ring

/-- Off the branch cut of the logarithm in the integrand. -/
theorem rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion.heads rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_sum_of_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion.heads])
    (fun E _ env hc t hF => frequently_quadratic_off_branch_cut (by decide) ?_ hF) fun E _ env hc t ht hcut => ?_
  · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    have ht := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF.self_of_nhds
    simp only [rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion] at hc ht
    read_rule at hc ht
    exact Section07_03_04.quadratic_coefficient_ne_zero_or_constant_pos (by linear_combination hc.1) (t := t) (by tauto) hc.2
  · simp only [rubi07_03_04Rule148LogOfQuadraticBinomialTimesArctanhOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht hcut ⊢
    read_rule at hc ht hcut ⊢
    have hA : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t) := by tauto
    have m1 : 1 + env "c" * t ∈ Complex.slitPlane := hA.1
    have m2 : 1 + -1 * env "c" * t ∈ Complex.slitPlane := by
      have := hA.2
      rwa [show 1 - env "c" * t = 1 + -1 * env "c" * t by ring] at this
    have l1 := ln_defined_of_mem_slitPlane E m1
    have l2 := ln_defined_of_mem_slitPlane E m2
    have e := (InverseFunctionValueLaws.complexWithHeads E).arctanh_ln _ hA
    replace e := e.2.2
    rw [show 1 + -(env "c" * t) = 1 + -1 * env "c" * t by ring] at e
    refine ⟨fun n => if n = "I1" then fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f" + env "g" * v ^ 2) +
          -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * env "c" * v) + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + env "c" * v)
        else if n = "I2" then fun _ => -1 * 1 * 2⁻¹ else fun _ => 1 * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
    · simp
      ring
    · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_factors_zero_complex E (by linear_combination hc.1) hcut m1 m2, by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (-(2 : ℂ)⁻¹), by tauto⟩, by simpa using hasDerivAt_const t ((2 : ℂ)⁻¹), by tauto⟩
    · have two : ¬(2 : ℂ) = 0 := two_ne_zero
      tauto
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
      read_rule
      rw [e]
      ring

/-- Off the branch cuts of the two logarithms. -/
theorem rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01.heads rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_sum_of_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01.heads])
    (fun E _ => branchCutsAreThin_cons (branchCutsAreThin_of_deriv fun env _ t ht => ?_) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) ?_ hF) fun E _ env hc t ht hcut => ?_
  · simp only [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01] at ht ⊢
    read_rule at ht ⊢
    have q0 : ¬env "c" * t = 0 := by tauto
    exact ⟨_, ((hasDerivAt_pow 2 t).const_mul (-1 * env "c" ^ 2)), by simpa [and_comm] using q0⟩
  · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    have ht := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF.self_of_nhds).1
    simp only [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01] at hc ht
    read_rule at hc ht
    have q0 : ¬env "c" * t = 0 := by tauto
    exact Section07_03_04.quadratic_coefficient_ne_zero_or_constant_pos (c := env "c") (by linear_combination hc) (t := t) (by tauto) (.inl (left_ne_zero_of_mul q0))
  · simp only [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht hcut ⊢
    read_rule at hc ht hcut ⊢
    obtain ⟨h0, h3⟩ := hcut
    have q0 : ¬env "c" * t = 0 := by tauto
    have hA : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have m1 : 1 + 1 * (env "c" * t)⁻¹ ∈ Complex.slitPlane := by rw [one_mul]; exact hA.1
    have m2 : 1 + -1 * 1 * (env "c" * t)⁻¹ ∈ Complex.slitPlane := by
      have := hA.2
      rwa [show 1 - (env "c" * t)⁻¹ = 1 + -1 * 1 * (env "c" * t)⁻¹ by ring] at this
    have l1 := ln_defined_of_mem_slitPlane E m1
    have l2 := ln_defined_of_mem_slitPlane E m2
    have l3 := ln_defined_of_mem_slitPlane E h3
    have e := (InverseFunctionValueLaws.complexWithHeads E).arctanh_ln _ hA
    replace e := e.2.2
    rw [show 1 + -(env "c" * t)⁻¹ = 1 + -1 * 1 * (env "c" * t)⁻¹ by ring, show 1 + (env "c" * t)⁻¹ = 1 + 1 * (env "c" * t)⁻¹ by ring] at e
    refine ⟨fun n => if n = "I1" then fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f" + env "g" * v ^ 2) +
          -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (-1 * env "c" ^ 2 * v ^ 2) +
            -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * 1 * (env "c" * v)⁻¹) + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + 1 * (env "c" * v)⁻¹)
        else if n = "I2" then fun _ => 1
        else if n = "I3" then fun _ => -1 * 1 * 2⁻¹ else fun _ => 1 * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
    · simp
      ring
    · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_inv_factors_zero_complex E (by linear_combination hc) q0 h0 h3 m1 m2, by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (1 : ℂ), by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (-(2 : ℂ)⁻¹), by tauto⟩, by simpa using hasDerivAt_const t ((2 : ℂ)⁻¹), by tauto⟩
    · have two : ¬(2 : ℂ) = 0 := two_ne_zero
      tauto
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
      read_rule
      rw [e]
      ring

/-- Off the branch cuts of the two logarithms. -/
theorem rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion.heads rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_sum_of_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion.heads])
    (fun E _ => branchCutsAreThin_cons (branchCutsAreThin_of_deriv fun env _ t ht => ?_) fun env hc t hF =>
      frequently_quadratic_off_branch_cut (by decide) ?_ hF) fun E _ env hc t ht hcut => ?_
  · simp only [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion] at ht ⊢
    read_rule at ht ⊢
    have q0 : ¬env "c" * t = 0 := by tauto
    exact ⟨_, ((hasDerivAt_pow 2 t).const_mul (-1 * env "c" ^ 2)), by simpa [and_comm] using q0⟩
  · have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    have ht := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF.self_of_nhds).1
    simp only [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion] at hc ht
    read_rule at hc ht
    have q0 : ¬env "c" * t = 0 := by tauto
    exact Section07_03_04.quadratic_coefficient_ne_zero_or_constant_pos (c := env "c") (by linear_combination hc) (t := t) (by tauto) (.inl (left_ne_zero_of_mul q0))
  · simp only [rubi07_03_04Rule149LogOfQuadraticBinomialTimesArccothOverXExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc ht hcut ⊢
    read_rule at hc ht hcut ⊢
    obtain ⟨h0, h3⟩ := hcut
    have q0 : ¬env "c" * t = 0 := by tauto
    have hA : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have m1 : 1 + 1 * (env "c" * t)⁻¹ ∈ Complex.slitPlane := by rw [one_mul]; exact hA.1
    have m2 : 1 + -1 * 1 * (env "c" * t)⁻¹ ∈ Complex.slitPlane := by
      have := hA.2
      rwa [show 1 - (env "c" * t)⁻¹ = 1 + -1 * 1 * (env "c" * t)⁻¹ by ring] at this
    have l1 := ln_defined_of_mem_slitPlane E m1
    have l2 := ln_defined_of_mem_slitPlane E m2
    have l3 := ln_defined_of_mem_slitPlane E h3
    have e := (InverseFunctionValueLaws.complexWithHeads E).arctanh_ln _ hA
    replace e := e.2.2
    rw [show 1 + -(env "c" * t)⁻¹ = 1 + -1 * 1 * (env "c" * t)⁻¹ by ring, show 1 + (env "c" * t)⁻¹ = 1 + 1 * (env "c" * t)⁻¹ by ring] at e
    refine ⟨fun n => if n = "I1" then fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln (env "f" + env "g" * v ^ 2) +
          -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (-1 * env "c" ^ 2 * v ^ 2) +
            -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + -1 * 1 * (env "c" * v)⁻¹) + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ln (1 + 1 * (env "c" * v)⁻¹)
        else if n = "I2" then fun _ => 1
        else if n = "I3" then fun _ => -1 * 1 * 2⁻¹ else fun _ => 1 * 2⁻¹, fun Φ v => ?_, ?_, fun Φ => ?_, ?_⟩
    · simp
      ring
    · exact ⟨⟨by beta_reduce; rw [ite_eq_left rfl]; exact Section07_03_04.hasDerivAt_ln_quadratic_sub_ln_inv_factors_zero_complex E (by linear_combination hc) q0 h0 h3 m1 m2, by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (1 : ℂ), by tauto⟩,
        ⟨by simpa using hasDerivAt_const t (-(2 : ℂ)⁻¹), by tauto⟩, by simpa using hasDerivAt_const t ((2 : ℂ)⁻¹), by tauto⟩
    · have two : ¬(2 : ℂ) = 0 := two_ne_zero
      tauto
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, String.reduceEq, ite_true, ite_false]
      read_rule
      rw [e]
      ring

end OSR.Rubi
