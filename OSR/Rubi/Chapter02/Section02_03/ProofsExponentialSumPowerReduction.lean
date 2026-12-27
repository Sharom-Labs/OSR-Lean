module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Reduction of powers of an exponential plus a monomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The reduction with the nonzero denominator of the printed formula. -/
def rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition : CalculusRule := { rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction with
  id := "integration.rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition"
  conditions := [.ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition.conditions
      rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition.body rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition.result
      rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition, rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.exp x + P.pow x m) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : n + 1 ≠ 0 := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.exp v + P.pow v m) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => v) (fc.exp _) (hasDerivAt_id' t)).fun_add
    (K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)))).mul_const
    _).fun_neg).fun_add h1).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.exp t + P.pow t m) (n + 1) = P.pow (I.exp t + P.pow t m) n *
    (I.exp t + P.pow t m) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (I.exp t + P.pow t m) (n + 1) = W1 at *
  generalize P.pow (I.exp t + P.pow t m) n = W2 at *
  generalize P.pow t (m + (-1)) = W3 at *
  generalize P.pow t m = W4 at *
  have hex4 := fc.exp_ne t
  generalize I.exp t = ex1 at *
  generalize hz2 : ex1 + W4 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition_holds_real : rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition.HoldsForAllExponents .real :=
  rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition_holds_complex : rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi02_03Rule082XPowerTimesPowerOfSumOfXPowerAndExpReductionWithDenominatorCondition_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
