module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Data.String.Basic

@[expose] public noncomputable section

/-! # Quadratic binomial recurrences with exact integer shifts -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:24"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions
      rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.result
      rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg3 : ¬(e) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd4.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hbc.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t ^ 2) (p + (-1)) = P.pow (c + d * t ^ 2) p / (c + d * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e * t) (m + 4) = P.pow (e * t) m * (e * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize P.pow (e * t) (m + 1) = W5 at *
  generalize P.pow (e * t) (m + 4) = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule005XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:26"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions
      rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body
        rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.result
      rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1, hg1, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd4.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + (-3)) = P.pow (e * t) m / (e * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp4 : P.pow (e * t) (m + (-4)) = P.pow (e * t) m / (e * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (e * t) (m + (-3)) = W3 at *
  generalize P.pow (e * t) (m + (-4)) = W4 at *
  generalize P.pow (a + b * t ^ 2) p = W5 at *
  generalize P.pow (c + d * t ^ 2) p = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule007XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- The written recurrence without exponent-routing tests. -/
def rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors : CalculusRule := { rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction with
  id := "integration.rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q:28"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions
      rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body
        rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.result
      rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1, hg1, hg3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg2 : ¬e = 0 := by grind
  have hg4 : ¬(e) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd3.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd4.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e * t) (m + 4) = P.pow (e * t) m * (e * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize P.pow (e * t) (m + 1) = W5 at *
  generalize P.pow (e * t) (m + 4) = W6 at *
  generalize P.pow (e * t) m = W7 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t ^ 2 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_real :
    rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_real :
    let env : String → ℝ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1/2) rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_complex :
    rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors_instance_complex :
    let env : String → ℂ := fun k => if k = "d" then -1 else 1
    (∀ c ∈ rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1/2) rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors.body := by
  norm_num [rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReductionWithWrittenDivisors, rubi01_01_02_04Rule009XPowerTimesTwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

end OSR.Rubi
