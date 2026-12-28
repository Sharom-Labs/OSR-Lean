module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules028To030OfXPowerAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules031To032OfXPowerAndQuadraticBinomialByReduction
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Quartic recurrences under their written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Retain only the written scalar divisors not already supplied by source definedness. -/
def rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors : CalculusRule := { rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:27"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.conditions
      rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.body rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.result
      rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors, rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_real : rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_complex : rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule029XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Retain only the written scalar divisors not already supplied by source definedness. -/
def rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors : CalculusRule := { rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:28"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.conditions
      rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.body
        rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.result
      rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors, rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hg1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize P.pow (f * t) (m + (-2)) = W3 at *
  generalize P.pow (a + c * t ^ 4) p = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_real : rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_complex : rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule030XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Retain only the written scalar divisors not already supplied by source definedness. -/
def rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors : CalculusRule := { rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate with
  id := "integration.rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:29"
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.conditions
      rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.body
        rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.result
      rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors, rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd1.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_real : rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_complex : rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule031XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Retain only the written scalar divisors not already supplied by source definedness. -/
def rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors : CalculusRule := { rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:30"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.conditions
      rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.body
        rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.result
      rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors, rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hg2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_real : rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_complex : rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule032XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
