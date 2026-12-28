module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section
noncomputable section

/-! # Quartic recurrences under their written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Retain only the written scalar divisors not already supplied by source definedness. -/
def rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors : CalculusRule := { rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction with
  id := "integration.rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:23"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)] }

theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.conditions
      rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.body rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.result
      rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors, rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hg2, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 3 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_real : rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_complex : rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule025XPowerTimesQuadraticBinomialTimesQuarticTrinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Retain only the written scalar divisors not already supplied by source definedness. -/
def rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors : CalculusRule := { rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction with
  id := "integration.rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:24"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)] }

theorem rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.conditions
      rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.body rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.result
      rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors, rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hg2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 4).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 3 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_real : rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_complex : rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule026XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Retain only the written scalar divisors not already supplied by source definedness. -/
def rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors : CalculusRule := { rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:34"
  conditions := [.ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.conditions
      rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.body
      rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.result rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors, rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨ha, hm⟩ := hcs
  obtain ⟨hX, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  have hXr := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  push_cast at hXi hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 4)
    hQi.self_of_nhds (Toolkit.hasDerivAt_quartic_binomial a c t))).const_mul (d * (a * f * (m + 1))⁻¹)).add
      (hΦ.const_mul ((a * f ^ 2 * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring), K.pow_add_one p hQ0]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_real : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_complex : rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule036XPowerTimesQuadraticBinomialTimesQuarticBinomialPowerReductionWithExactDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
