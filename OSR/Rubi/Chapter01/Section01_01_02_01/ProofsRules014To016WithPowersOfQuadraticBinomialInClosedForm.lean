module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
public import OSR.Toolkit.EllipticRoot
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

/-! Substitutions with a factor that is constant over ℝ -/

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! ### `1/(a + b x²)`: `arctanh` -/

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then -1 else 1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, -1 + 1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = -1`, `b = 1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.Holds .complex := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then -1 else 1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, -1 + 1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

/-- `rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `b x² > -a`, although the integrand has one. -/
def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormCorrected : CalculusRule := { rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.id ++ "Corrected"
  result := match rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (Section01_01_02_01.halfLogAbsRatio w)
    | e => e }

theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormCorrected_holds_real_integer_exponents : rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormCorrected.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormCorrected, Section01_01_02_01.halfLogAbsRatio, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, hab, a0, b0⟩ := hcs
  obtain ⟨hb, ha⟩ := Section01_01_02_01.pos_and_neg_of_div_neg (a := b) (b := a) (by
    rw [← div_eq_mul_inv, div_neg_iff] at h ⊢; tauto) hab.symm
  have sa := Real.sqrt_pos.2 (neg_pos.2 ha)
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt (neg_pos.2 ha).le
  have eb := Real.sq_sqrt hb.le
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_half_log_abs_ratio_of_quadratic (c := -(√(-a) * √b)⁻¹) (f := fun v => √b * v * (√(-a))⁻¹)
    (fun v => by field_simp; rw [ea, eb]; ring)
    (((hasDerivAt_id t).const_mul √b).mul_const (√(-a))⁻¹)
    (by field_simp; rw [ea]) hF
  refine ⟨by simpa [sa.ne', sb.ne', ha.le, hb.le, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, ?_⟩
  convert h2 using 2
  ring

/-- `rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule014OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, Section01_01_02_01.complexWithHeads_lt_zero_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := Section01_01_02_01.complex_pos_and_pos_of_div_pos (a := -1 * a) (b := b)
    (by rwa [mul_assoc]) b0 hab
  obtain ⟨ma, na, ea⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real ha
  obtain ⟨mb, nb, eb⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real hb
  generalize ComplexFunctions.sqrt (-1 * a) = A, ComplexFunctions.sqrt b = B at *
  have ea' : a = -A ^ 2 := by rw [ea]; ring
  have eb' : b = B ^ 2 := eb.symm
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => B * v * A⁻¹) (c := -1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.Holds .complex := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

/-- `rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `x² > -a/b`, although the integrand has one. -/
def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormCorrected : CalculusRule := { rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.id ++ "Corrected"
  result := match rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (Section01_01_02_01.halfLogAbsRatio w)
    | e => e }

theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormCorrected_holds_real_integer_exponents : rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormCorrected.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormCorrected, Section01_01_02_01.halfLogAbsRatio, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, a0, b0⟩ := hcs
  have h : 0 < -(a * b⁻¹) := neg_pos.2 h
  have sc := Real.sqrt_pos.2 h
  have ec := Real.sq_sqrt h.le
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_half_log_abs_ratio_of_quadratic (b := b) (c := √(-(a * b⁻¹)) * a⁻¹) (f := fun v => v * (√(-(a * b⁻¹)))⁻¹)
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp; ring)
    ((hasDerivAt_id t).mul_const (√(-(a * b⁻¹)))⁻¹)
    (by rw [one_mul, mul_right_comm, mul_inv_cancel₀ sc.ne', one_mul]) hF
  exact ⟨by simpa [sc.ne', (neg_pos.1 h).le, a0, b0, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, h2⟩

/-- `rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule015OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_lt_zero_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, -⟩ := hc
  rw [← mul_assoc] at h0
  obtain ⟨mc, nc, ec⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real h0
  generalize ComplexFunctions.sqrt (-1 * a * b⁻¹) = C at *
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => v * C⁻¹) (c := C * a⁻¹) a0
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp; ring)
    ((hasDerivAt_id t).mul_const C⁻¹)
    (by field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨b0, .inl mc⟩, a0⟩, ⟨⟨b0, .inl mc⟩, nc⟩, hv⟩, h2⟩

/-! ### `(a + b x²)^(-1/2)` -/

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (R : EllipticRadicandLaws I P) (A : InverseFunctionDerivativeLaws I)
    (hD : ∀ w, I.rootDefined (1 + w ^ 2) 2 → 1 + w ^ 2 ≠ 0 → I.fnDefined .arcsinh w) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.conditions rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.body rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, -eventually_and] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨da, a0⟩ := R.pos _ ha
  obtain ⟨db, b0⟩ := R.pos _ hb
  have sa := R.sq _ da
  have sb := R.sq _ db
  have ra := R.root_ne_zero da a0
  have rb := R.root_ne_zero db b0
  have e : ∀ v, a + b * v ^ 2 = a * (1 + (I.root b 2 * v * (I.root a 2)⁻¹) ^ 2) := fun v => by
    field_simp
    rw [sa, sb]
    ring
  simp only [e] at hF ⊢
  have h : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsinh (I.root b 2 * v * (I.root a 2)⁻¹) :=
    hF.mono fun v hv => by
      obtain ⟨m1, m2⟩ := R.mul _ _ ha hv.1
      exact hD _ m1 fun h0 => hv.2 (by
        have := R.sq _ hv.1
        rw [h0, mul_zero] at this ⊢
        simpa using this)
  refine ⟨h.mono fun v hv => by tauto, ?_⟩
  have h1 := h.self_of_nhds
  have hl : HasDerivAt (fun v => I.root b 2 * v * (I.root a 2)⁻¹) (I.root b 2 * (I.root a 2)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul (I.root b 2)).mul_const (I.root a 2)⁻¹
  refine (((A.arcsinh _ h1).comp t hl).mul_const (I.root b 2)⁻¹).congr_deriv ?_
  rw [(R.mul _ _ ha hF.self_of_nhds.1).2]
  field_simp

end

theorem rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (EllipticRadicandLaws.real HeadInterpretation.none) InverseFunctionDerivativeLaws.real fun _ _ _ => trivial

theorem rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_complex_integer_exponents : rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm.Holds .complex :=
  rubi01_01_02_01Rule016OneOverSqrtQuadraticBinomialClosedForm_holds_of_laws_integer_exponents (EllipticRadicandLaws.complex HeadInterpretation.none) InverseFunctionDerivativeLaws.complex fun w h h0 => by
    have h1 : 1 + w ^ 2 ∈ Complex.slitPlane := h.2.resolve_right h0
    rw [add_comm] at h1
    exact h1

end OSR.Rubi
