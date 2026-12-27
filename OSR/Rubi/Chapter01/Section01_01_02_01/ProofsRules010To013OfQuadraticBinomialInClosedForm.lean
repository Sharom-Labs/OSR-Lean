module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.Lemmas.ReciprocalSquare
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

/-! Substitutions with a factor that is constant over ℝ -/

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! ### `1/(a + b x²)`: `arctan` -/

theorem rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨h, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := Section01_01_02_01.pos_and_pos_of_div_pos h.2 hab
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt hb.le
  refine ⟨by simp [ha.le, hb.le, sa.ne', sb.ne'], ?_⟩
  have hl : HasDerivAt (fun v => √b * v * (√a)⁻¹) (√b * (√a)⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul √b).mul_const (√a)⁻¹
  refine (hl.arctan.const_mul ((√b)⁻¹ * (√a)⁻¹)).congr_deriv ?_
  have : 0 < a + b * t ^ 2 := by positivity
  field_simp
  rw [ea, eb]
  ring

/-- counterexample: at `a = b = 1` the result is `arctan x`, which is not continuous at `x = 2i`, on
its branch cut; the integrand `1/(1 + x²)` is defined there. -/
theorem rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm.Holds .complex := fun h => by
  refine Section01_01_02_01.not_continuousAt_arctan_two_mul_I ?_
  have := (h (fun _ => 1) (by
    simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt
  · simpa [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, ComplexFunctions.sqrt] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), 1 + v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv

/-- `rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule010OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := Section01_01_02_01.complex_pos_and_pos_of_div_pos h0 b0 hab
  obtain ⟨ma, na, ea⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real ha
  obtain ⟨mb, nb, eb⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real hb
  generalize ComplexFunctions.sqrt a = A, ComplexFunctions.sqrt b = B at *
  have ea' : a = A ^ 2 := ea.symm
  have eb' : b = B ^ 2 := eb.symm
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctan_of_quadratic (f := fun v => B * v * A⁻¹) (c := 1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨h, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := Section01_01_02_01.pos_and_pos_of_div_pos (a := -a) (b := -b)
    (by simpa [inv_neg] using h.2) (by simpa using hab)
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 hb
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt hb.le
  refine ⟨by simp [sa.ne', sb.ne', neg_nonneg.1 ha.le, neg_nonneg.1 hb.le], ?_⟩
  have hl : HasDerivAt (fun v => √(-b) * v * (√(-a))⁻¹) (√(-b) * (√(-a))⁻¹) t := by
    simpa using ((hasDerivAt_id t).const_mul √(-b)).mul_const (√(-a))⁻¹
  refine ((hl.arctan.const_mul ((√(-b))⁻¹ * (√(-a))⁻¹)).neg).congr_deriv ?_
  have : a + b * t ^ 2 < 0 := by nlinarith [sq_nonneg t]
  have := this.ne
  field_simp
  rw [ea, eb]
  field_simp
  ring

/-- counterexample: at `a = b = -1` the result is `-arctan x`, which is not continuous at `x = 2i`,
on its branch cut; the integrand `1/(-1 - x²)` is defined there. -/
theorem rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm.Holds .complex := fun h => by
  refine Section01_01_02_01.not_continuousAt_arctan_two_mul_I ?_
  have := (h (fun _ => -1) (by
    simp [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt.neg
  · simpa [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, eval, FieldInterpretation.complex, ComplexFunctions.sqrt, intValue?_neg_one_complex] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), -1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex,
        intValue?_two_complex] using hv

/-- `rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule011OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, Section01_01_02_01.complexWithHeads_lt_zero_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := Section01_01_02_01.complex_pos_and_pos_of_div_pos (a := -1 * a) (b := -1 * b)
    (by rwa [show -1 * a * (-1 * b)⁻¹ = a * b⁻¹ by field_simp]) (by simpa using b0) hab
  obtain ⟨ma, na, ea⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real ha
  obtain ⟨mb, nb, eb⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real hb
  generalize ComplexFunctions.sqrt (-1 * a) = A, ComplexFunctions.sqrt (-1 * b) = B at *
  have ea' : a = -A ^ 2 := by rw [ea]; ring
  have eb' : b = -B ^ 2 := by rw [eb]; ring
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctan_of_quadratic (f := fun v => B * v * A⁻¹) (c := -1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

theorem rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, a0, b0⟩ := hcs
  have sc := Real.sqrt_pos.2 h
  have ec := Real.sq_sqrt h.le
  refine ⟨by simp [sc.ne', h.le, a0, b0], ?_⟩
  have hl : HasDerivAt (fun v => v * (√(a * b⁻¹))⁻¹) (√(a * b⁻¹))⁻¹ t := by
    simpa using (hasDerivAt_id t).mul_const (√(a * b⁻¹))⁻¹
  refine (hl.arctan.const_mul (√(a * b⁻¹) * a⁻¹)).congr_deriv ?_
  generalize √(a * b⁻¹) = s at *
  have hb : b = a / s ^ 2 := by rw [ec]; field_simp
  have h2 : 0 < s ^ 2 + t ^ 2 := by positivity
  have h3 := h2.ne'
  rw [hb]
  field_simp

/-- counterexample: at `a = b = 1` the result is `arctan x`, which is not continuous at `x = 2i`, on
its branch cut; the integrand `1/(1 + x²)` is defined there. -/
theorem rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm.Holds .complex := fun h => by
  refine Section01_01_02_01.not_continuousAt_arctan_two_mul_I ?_
  have := (h (fun _ => 1) (by
    simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]) (2 * Complex.I) ?_).2.continuousAt
  · simpa [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, eval, FieldInterpretation.complex, ComplexFunctions.sqrt, intValue?_neg_one_complex] using this
  · have : ∀ᶠ v : ℂ in 𝓝 (2 * Complex.I), 1 + v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by rw [mul_pow, Complex.I_sq]; norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex,
        intValue?_two_complex] using hv

/-- `rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result is not continuous across the cut of arctan, although
the integrand is differentiable there. -/
def rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule012OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, -⟩ := hc
  obtain ⟨mc, nc, ec⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real h0
  generalize ComplexFunctions.sqrt (a * b⁻¹) = C at *
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctan_of_quadratic (f := fun v => v * C⁻¹) (c := C * a⁻¹) a0
    (fun v => by rw [mul_pow, inv_pow, ec]; field_simp)
    ((hasDerivAt_id t).mul_const C⁻¹)
    (by field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨b0, .inl mc⟩, a0⟩, ⟨⟨b0, .inl mc⟩, nc⟩, hv⟩, h2⟩

/-! ### `1/(a + b x²)`: `arctanh` -/

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, which has no value over ℝ. -/
theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.Holds .real := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real]
  · have : ∀ᶠ v : ℝ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real] using hv
  · simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.real, intValue?_neg_one_real, intValue?_two_real]

/-- counterexample: at `a = 1`, `b = -1`, `x = 2` the integrand is defined, but the result contains
`arctanh 2`, and `2` is on the branch cut of `arctanh`. -/
theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.Holds .complex := by
  refine not_antiderivativeHoldsUnderConditions_of_result_not_defined (fun s => if s = "a" then 1 else -1) 2 ?_ ?_ ?_
  · simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex]
  · have : ∀ᶠ v : ℂ in 𝓝 2, 1 + -1 * v ^ 2 ≠ 0 :=
      ContinuousAt.eventually_ne (by fun_prop) (by norm_num)
    exact this.mono fun v hv => by
      simpa [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex] using hv
  · simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Defined, eval, FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff]

/-- `rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm` with `½ ln|(1 + w)/(1 - w)|` for `arctanh w`. Without it: over ℝ `arctanh w` has no
value where `b x² < -a`, although the integrand has one. -/
def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormCorrected : CalculusRule := { rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.id ++ "Corrected"
  result := match rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.result with
    | .app2 .mul c (.app1 .arctanh w) => .app2 .mul c (Section01_01_02_01.halfLogAbsRatio w)
    | e => e }

theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormCorrected_holds_real_integer_exponents : rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormCorrected.Holds .real := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormCorrected, Section01_01_02_01.halfLogAbsRatio, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, -abs_mul, -abs_inv, -mul_inv_rev, -abs_pos, -Real.log_abs] at hcs hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h⟩, hab, a0, b0⟩ := hcs
  obtain ⟨ha, hb⟩ := Section01_01_02_01.pos_and_neg_of_div_neg h hab
  have sa := Real.sqrt_pos.2 ha
  have sb := Real.sqrt_pos.2 (neg_pos.2 hb)
  have ea := Real.sq_sqrt ha.le
  have eb := Real.sq_sqrt (neg_pos.2 hb).le
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_half_log_abs_ratio_of_quadratic (c := (√a * √(-b))⁻¹) (f := fun v => √(-b) * v * (√a)⁻¹)
    (fun v => by field_simp; rw [ea, eb]; ring)
    (((hasDerivAt_id t).const_mul √(-b)).mul_const (√a)⁻¹)
    (by field_simp; rw [ea]) hF
  exact ⟨by simpa [sa.ne', sb.ne', ha.le, hb.le, -abs_mul, -abs_inv, -abs_pos, -Real.log_abs] using h1, h2⟩

/-- `rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm` with a change: only points x are taken where 1 + b x²/a is not a real number ≤ 0
(`offCutComplex`). Without it: over ℂ the printed result has no value on the cut of arctanh, although the
integrand has one. -/
def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm with
  id := rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [Section01_01_02_01.onePlusBTimesXSquaredOverA] }

/-- The heads `rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate` uses, with their registered meanings. -/
def rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate .complex := .of_off_all_cuts (by decide) <| by
  refine Section01_01_02_01.holdsOffAllCutsWithHeads_reciprocal_quadratic_of_hasDerivAt rfl rfl rfl rfl rfl (by simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm])
    (by simp [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm]) fun E env hc a0 b0 t h => ?_
  simp only [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm, List.forall_mem_cons, ConditionHoldsWithPowers] at hc
  slope_values [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate] at hc ⊢
  slope_values [rubi01_01_02_01Rule013OneOverQuadraticBinomialClosedForm] at hc ⊢
  simp only [Section01_01_02_01.complex_power_defined_neg_one_iff, Section01_01_02_01.complexWithHeads_pow_neg_one, Section01_01_02_01.complexWithHeads_rootDefined_two_iff, Section01_01_02_01.complexWithHeads_root_two_eq_sqrt, Section01_01_02_01.complexWithHeads_zero_lt_iff, Section01_01_02_01.complexWithHeads_lt_zero_iff] at hc ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨-, h0⟩, hab, -⟩ := hc
  obtain ⟨ha, hb⟩ := Section01_01_02_01.complex_pos_and_pos_of_div_pos (a := a) (b := -1 * b)
    (by rwa [show a * (-1 * b)⁻¹ = -1 * (a * b⁻¹) by field_simp]) (by simpa using b0) hab
  obtain ⟨ma, na, ea⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real ha
  obtain ⟨mb, nb, eb⟩ := Section01_01_02_01.sqrt_ne_zero_and_sq_of_positive_real hb
  generalize ComplexFunctions.sqrt a = A, ComplexFunctions.sqrt (-1 * b) = B at *
  have ea' : a = A ^ 2 := ea.symm
  have eb' : b = -B ^ 2 := by rw [eb]; ring
  obtain ⟨h1, h2⟩ := Section01_01_02_01.hasDerivAt_arctanh_of_quadratic (f := fun v => B * v * A⁻¹) (c := 1 * (A * B)⁻¹) a0
    (fun v => by rw [ea', eb']; field_simp; ring)
    (((hasDerivAt_id t).const_mul B).mul_const A⁻¹)
    (by rw [ea']; field_simp) h
  exact ⟨h1.mono fun v hv => ⟨⟨⟨.inl ma, .inl mb⟩, mul_ne_zero na nb⟩, ⟨.inl mb, .inl ma, na⟩, hv⟩, h2⟩

end OSR.Rubi
