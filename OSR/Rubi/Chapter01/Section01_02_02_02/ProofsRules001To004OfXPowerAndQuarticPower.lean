module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_02_02_02.Lemmas
import OSR.Toolkit.QuarticRuleCopies
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.2.2 #r1222c1: taking `x^2` out of the binomial. -/
theorem rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting_holds_real : rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.HoldsOffAllCuts .real
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.conditions
    rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.body rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.result
      rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.integrals
  intro env hcs t hF
  simp [rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_pow_defined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (FieldInterpretation.real.toInt?_eq _ _).1 hk
  have hf : ∀ x : ℝ, b * x ^ 2 + c * x ^ 4 = x ^ 2 * (b + c * x ^ 2) := fun x => by ring
  have hdx := h1.mono fun x h => mul_ne_zero_iff.1 (Toolkit.base_ne_zero_of_pow_defined h)
  have d0 := hdx.self_of_nhds.1
  have hn : ∀ᶠ x in 𝓝 t, b + c * x ^ 2 ≠ 0 := h2.mono fun x h =>
    right_ne_zero_of_mul (by rw [← hf]; exact Toolkit.base_ne_zero_of_pow_defined h)
  refine ⟨⟨h1.mono fun x h => ?_, hn.mono fun x h => Or.inr ⟨h, k, rfl⟩⟩, fun Φ i =>
    ⟨⟨Or.inr ⟨d0, 2 * k, by push_cast; ring⟩, Or.inl ?_⟩, (i.const_mul _).congr_deriv ?_⟩⟩
  · simpa using Section01_02_02_02.pow_defined_add_int (2 * k) h
  · exact Section01.real_pow_ne_zero_of_defined (Or.inr ⟨d0, 2 * k, by push_cast; ring⟩)
  have e2 : PowerExtension.real.pow (d * t) (m + 2 * k) = PowerExtension.real.pow (d * t) m * (d * t) ^ (2 * k)
    :=
    PowerDerivativeLaws.real.pow_eq_pow_mul_zpow (2 * k) (Toolkit.base_ne_zero_of_pow_defined h1.self_of_nhds) (by push_cast; ring)
  have e3 : PowerExtension.real.pow d (2 * k) = d ^ (2 * k) := by
    have := Section01.real_pow_intCast_eq_zpow d (2 * k)
    push_cast at this
    exact this
  have t0 := hdx.self_of_nhds.2
  rw [e2, e3, Section01.real_pow_intCast_eq_zpow, Section01.real_pow_intCast_eq_zpow, hf, mul_zpow, mul_zpow, ← zpow_natCast t 2, ← zpow_mul]
  have := zpow_ne_zero (2 * k) d0
  field_simp
  push_cast
  ring

end

section
open OSR OSR.Calculus

/-- `r1222c3` with the condition `c ≠ 0`. -/
def rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #3: lowering `m` by 2. -/
theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1222c4` with the conditions `b ≠ 0` and `p + 1 ≠ 0`. -/
def rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm with
    id := rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #4: closed form. -/
theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.conditions
      rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.body
        rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate, rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_real : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_complex : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm_holds_complex : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm, rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm_holds_real : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm, rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_real.off_all_cuts_real
