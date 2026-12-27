module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.QuarticRuleCopies
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsUnreleasedRules024To027AndVersion4_16Rules009To015
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #21: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.conditions
      rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.body rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.result
      rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2, -, hi1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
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

theorem rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.HoldsOffAllCuts .real
  exact rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  show rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.HoldsOffAllCuts .complex
  exact rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction) rfl []
    (by simp [rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction]) (by simp)
    rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction) rfl []
    (by simp [rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction]) (by simp)
    rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction_holds_real.off_all_cuts_real
