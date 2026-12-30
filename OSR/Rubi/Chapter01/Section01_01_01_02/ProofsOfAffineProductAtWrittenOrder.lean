module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsReductions
import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRules001To005WithPowersOfLinear

@[expose] public section

/-! # The affine product relation already forces the divisor to be nonzero -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The release formula uses its pattern and coefficient relation without an extra guard. -/
def rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormAsPrinted : CalculusRule :=
  {rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm with
    id := rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:4"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2)))) (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0)] }

local notation "written" => rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormAsPrinted
local notation "original" => rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm
local notation "guarded" => rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate

private theorem holds_written_affine_product {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" (written).conditions (written).body (written).result := by
  intro env hc
  have ad : env "a" * env "d" ≠ 0 := mul_ne_zero
    (by
      have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormAsPrinted, rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h)
    (by
      have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormAsPrinted, rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h)
  have hrel := hc (guarded).conditions[0] (by simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormAsPrinted, rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm, rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate])
  have hval : env "a" * env "d" + -1 * env "b" * env "c" * (env "m" + 2) = 0 := by
    simpa [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hrel
  have hd : env "b" * (env "m" + 2) ≠ 0 := by
    intro hz
    have hprod : -1 * env "b" * env "c" * (env "m" + 2) = 0 := by
      rw [show -1 * env "b" * env "c" * (env "m" + 2) = -(env "c") * (env "b" * (env "m" + 2)) by ring, hz, mul_zero]
    rw [hprod, add_zero] at hval
    exact ad hval
  apply rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws I P K env
  intro c hm
  simp only [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hrel
  · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hd

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormAsPrinted_holds_real :
    (written).HoldsForAllExponents .real := holds_written_affine_product PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormAsPrinted_holds_complex :
    (written).HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| holds_written_affine_product PowerDerivativeLaws.complex

/-- The original affine-pair reduction with the written order selectors. -/
def rubi01_01_01_02Rule018TwoLinearPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_01_02Rule018TwoLinearPowersReduction with
    id := rubi01_01_01_02Rule018TwoLinearPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m:18"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
      .eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1),
      .gt (.var "m") (.int 0),
      .or (.int (.var "m")) (.gt (.var "a") (.int 0)),
      .or (.int (.var "m")) (.gt (.var "c") (.int 0)),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0)] }

theorem rubi01_01_01_02Rule018TwoLinearPowersReductionAsPrinted_holds_real : rubi01_01_01_02Rule018TwoLinearPowersReductionAsPrinted.HoldsForAllExponents .real := by
  intro env hc
  have heq := hc (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)) (by simp [rubi01_01_01_02Rule018TwoLinearPowersReductionAsPrinted])
  have hshift := hc (.eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (by simp [rubi01_01_01_02Rule018TwoLinearPowersReductionAsPrinted])
  have hd := hc (.ne (.var "d") (.int 0)) (by simp [rubi01_01_01_02Rule018TwoLinearPowersReductionAsPrinted])
  have hm := hc (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_02Rule018TwoLinearPowersReductionAsPrinted])
  have hshift' : env "m" + -(env "n") = 1 := by simpa [evalWithPowers] using hshift.2.2
  have hm' : 0 < env "m" := by simpa [FieldInterpretation.real, evalWithPowers] using hm.2.2
  have hnon : env "n" + 1 ≠ 0 := by
    rw [← show env "m" = env "n" + 1 by linarith]
    exact hm'.ne'
  apply rubi01_01_01_02Rule018TwoLinearPowersReduction_holds_of_laws InterpretationLaws.real .real env
  intro c hmem
  simp only [rubi01_01_01_02Rule018TwoLinearPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl
  · exact heq
  · exact hshift
  · exact hd
  · exact ⟨by simp [DefinedWithPowers], trivial, by simpa [evalWithPowers] using hnon⟩

end OSR.Rubi
