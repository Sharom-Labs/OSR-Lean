module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules073To084OfXPowerTimesQuarticPowerOverQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `r1224c78` with the condition `d ≠ 0`. -/
def rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "p") (.int 0),
    .gt (.int (-2)) (.var "m")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #78: splitting into two integrals. -/
theorem rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord2.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬(f) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + (-1)) = P.pow (a + c * t ^ 4) p / (a + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 4) = P.pow (f * t) m * (f * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 4) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1224c79` with the conditions `d ≠ 0` and `e ≠ 0`. -/
def rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "p") (.int 0),
    .gt (.int 0) (.var "m")] ++ [.ne (.var "d") (.int 0), .ne (.var
      "e") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.4 #79: splitting into two integrals. -/
theorem rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, ho1, ho2, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl [(.ne (.pow (.var "d") (.int 2)) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0))]
    (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl [(.ne (.pow (.var "d") (.int 2)) (.int 0)), (.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "f") (.int 4))) (.int 0))]
    (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_04Rule078XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_holds_real : rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_02_02_04Rule079XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real.off_all_cuts_real
