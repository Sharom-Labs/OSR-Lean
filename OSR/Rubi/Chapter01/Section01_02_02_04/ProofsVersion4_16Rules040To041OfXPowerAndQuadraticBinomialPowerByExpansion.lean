module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules105To109AndUnreleasedRules090To091AndVersion4_16Rules007To043OfXPowerTimesPowersOfQuadraticBinomialAndQuartic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1224r40` with the condition `c ≠ 0`. -/
def rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion with
    id := rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "q"),
    .gt (.var "m") (.int 3)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #40: splitting into two integrals. -/
theorem rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (f * t) (m + (-4)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1224r41` with the condition `c ≠ 0`. -/
def rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion with
    id := rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nint (.var "q"),
    .gt (.var "q") (.int 0),
    .gt (.var "m") (.int 1),
    .ge (.int 3) (.var "m")] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #41: splitting into two integrals. -/
theorem rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.body
        rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.result
      rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, -, ho1, hl1, -, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion_holds_complex : rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion_holds_real : rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_complex : rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion_holds_real : rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate_holds_real.off_all_cuts_real
