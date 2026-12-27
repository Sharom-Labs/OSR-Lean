module

public import OSR.Calculus
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerValues

@[expose] public section
noncomputable section

/-! # Section 1.1.1.3, about the statements of its rules: the proof of list rule 30, which splits the integral in two

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm_holds_of_laws_integer_exponents_for_split_result {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    (C : DerivativeLaws I) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (cs : List Condition) (hc : Condition.gt (.var "n") (.int 0) ∈ cs) :
    ReductionHolds I "x" cs rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm.body Toolkit.cTimesFirstPlusDTimesSecondIntegral Toolkit.integrandsOfLinearFactorSplit := by
  refine two_integral_expansion_holds_of_pointwise_eq C _ Toolkit.productOfLinearPowersMNMinusOneP (.app2 .mul (.var "x") Toolkit.productOfLinearPowersMNMinusOneP) (.var "c") (.var "d")
    (by decide) (by decide) ?_
  intro env hcs t hF
  have h0 := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm, Toolkit.linearExpression, Defined, eval, hm] at h0
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm, Toolkit.linearExpression, Defined, eval, hn] at h0
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm, Toolkit.linearExpression, Defined, eval, hp] at h0
  have en := (I.toInt?_eq _ _).mp hn
  have hpos : 0 < n := Toolkit.int_lt_of_interpretation_lt hlt (by simpa [Condition.Holds, Defined, eval, en] using hcs _ hc)
  have read : I.toInt? (env "n" + -1) = some (n + -1) := (I.toInt?_eq _ _).mpr (by simp [en])
  norm_num [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm, Toolkit.linearExpression, Defined, eval, hm, hn, hp] at h0
  refine ⟨trivial, trivial, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm, Toolkit.productOfLinearPowersMNMinusOneP, Toolkit.linearExpression, Defined, IsDifferentiable, eval, Expr.varList, hm, hn, hp, read]
  all_goals try solve | grind -ring
  rw [← Toolkit.zpow_pred_mul_self (env "c" + env "d" * t) n hpos.ne' (by omega)]
  ring

end

end OSR.Rubi
