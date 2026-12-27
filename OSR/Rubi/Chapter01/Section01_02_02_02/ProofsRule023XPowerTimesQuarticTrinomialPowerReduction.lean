module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.QuarticRuleCopies
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `r1222c23` with the condition `a ≠ 0`. -/
def rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy with
    id := "integration.rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate"
    conditions := rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy.conditions ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #23: raising `p` by 1. -/
theorem rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.result
      rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hd1.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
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

theorem rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy]) (by simp)
    rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy]) (by simp)
    rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real
