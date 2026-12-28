module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.ReductionFormula
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_02_02_02.Lemmas
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules014To016OfQuarticTrinomialPower
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.QuadraticRadicands
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.QuarticRuleCopies
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Quartic primitives with endpoint conditions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Keep the algebraic balance and the scalar divisors in the written primitive. -/
def rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors : CalculusRule := { rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm with
  id := "integration.rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m:4"
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors.conditions
      rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors.body
        rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors.result := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors, rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn2, hpz⟩ := hcs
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

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors_holds_real : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors_holds_off_all_cuts : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors_holds_complex : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormAtWrittenDivisors_holds_off_all_cuts

/-- Keep the algebraic balance and the scalar divisors in the written primitive. -/
def rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors : CalculusRule := { rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm with
  id := "integration.rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:4"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5)) (.int 0),
    .ne (.var "p") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

theorem rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors.conditions
      rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors.body
        rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors.result := by
  intro env hcs t hF
  simp [rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors, rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, he2, hn1, hn2, hpz⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := left_ne_zero_of_mul hba0
  have hg2 : ¬2 * p + 1 = 0 := by grind
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hbb.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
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
  generalize hw1 : p + 1 = w1 at *
  generalize hw2 : 2 * p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors_holds_real : rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors_holds_off_all_cuts : rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors_holds_complex : rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Version4_16Rule004XPowerTimesQuarticTrinomialPowerClosedFormAtWrittenDivisors_holds_off_all_cuts

end OSR.Rubi
