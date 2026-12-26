module

public import OSR.Rubi.Chapter01.Section01_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
public import OSR.SymDeriv
public import OSR.Toolkit.BinomialProducts
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearRootArccosh
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm_holds_real_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.body rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.result
  refine antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real _ _ ?_
  intro env hcs t hF
  have hg := hcs (.ne Toolkit.bcMinusAd (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm])
  norm_num [Condition.Holds, Toolkit.bcMinusAd, Defined, eval] at hg
  have h := hF.self_of_nhds
  norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Defined, eval, Toolkit.toInt_real_neg_one] at h
  obtain ⟨ha, hc⟩ := h
  have logDef : ∀ x, FieldInterpretation.real.lnDefined x ↔ 0 < x := fun _ => Iff.rfl
  have logOk : ∀ x, DerivativeLaws.real.lnOk x ↔ 0 < x := fun _ => Iff.rfl
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Toolkit.bcMinusAd, Toolkit.halfLogarithmOfSquare, IsDifferentiable, derivativeExpr, Defined, eval,
    Expr.varList, Toolkit.toInt_real_neg_one, logDef, logOk, mul_self_pos.mpr ha, mul_self_pos.mpr hc, hg]
  have balance : env "b" * (env "c" + env "d" * t) - (env "a" + env "b" * t) * env "d" =
      env "b" * env "c" - env "a" * env "d" := by ring
  generalize env "a" + env "b" * t = u at ha balance ⊢
  generalize env "c" + env "d" * t = v at hc balance ⊢
  generalize env "b" * env "c" - env "a" * env "d" = D at hg balance ⊢
  field_simp
  linear_combination -2 * balance

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm_not_holds_complex_integer_exponents : ¬ rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.body rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm.result
  intro h
  let env : String → ℂ := fun s => if s = "b" ∨ s = "c" then 1 else 0
  have hm : FieldInterpretation.complex.toInt? (-1 : ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)
  have hc := h env (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.bcMinusAd, Condition.Holds, Defined, eval, env]) Complex.I (by
    filter_upwards [eventually_ne_nhds Complex.I_ne_zero] with v hv
    norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Defined, eval, env, hv, hm])
  apply Section01_01.complex_half_log_sq_not_continuousAt_I
  convert hc.2.continuousAt using 1
  funext v
  have log : FieldInterpretation.complex.ln = Complex.log := rfl
  norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionLogOfSquaresForm, Toolkit.linearExpression, Toolkit.bcMinusAd, Toolkit.halfLogarithmOfSquare, eval, env, hm, log]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.body rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have hg := hcs (.eq Toolkit.bcMinusAd (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase])
  have hb := hcs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase])
  norm_num [Condition.Holds, Toolkit.bcMinusAd, Defined, eval] at hg hb
  have hm : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have h2 : I.toInt? (-2 : 𝕜) = some (-2) := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Defined, eval, hm] at h
  obtain ⟨ha, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, IsDifferentiable, derivativeExpr, Defined, eval, Expr.varList, hm, h2, hb, hc]
  have balance : env "b" * (env "c" + env "d" * t) - (env "a" + env "b" * t) * env "d" =
      env "b" * env "c" - env "a" * env "d" := by ring
  generalize env "a" + env "b" * t = u at ha balance ⊢
  generalize env "c" + env "d" * t = v at hc balance ⊢
  rw [hg] at balance
  field_simp
  linear_combination balance

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_real_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.Holds .real :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_complex_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase.Holds .complex :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionProportionalCase_holds_of_laws_integer_exponents DerivativeLaws.complex

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.body rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase])
  have hd := hcs (.eq (.var "d") (.int 0)) (by simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hb hd
  have hm : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, Defined, eval, hm, hb, hd] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase, Toolkit.reciprocalOfProductOfLinearFactors, Toolkit.linearExpression, IsDifferentiable, derivativeExpr, Defined, eval, Expr.varList, hm, hb, hd, h]

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_real_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.Holds .real :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_complex_integer_exponents : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase.Holds .complex :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_01_01_02Rule005TwoLinearPowersRewriting.conditions rubi01_01_01_02Rule005TwoLinearPowersRewriting.body rubi01_01_01_02Rule005TwoLinearPowersRewriting.result rubi01_01_01_02Rule005TwoLinearPowersRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rubi01_01_01_02Rule005TwoLinearPowersRewriting])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rubi01_01_01_02Rule005TwoLinearPowersRewriting,Defined,eval,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^2)))=(env "a"+(env "b"*z))*(env "c"+(env "d"*z)) := by
    linear_combination -z*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_01_01_02Rule005TwoLinearPowersRewriting,Defined,eval,hm,i2,i3,i4] at hz
    normalise [rubi01_01_01_02Rule005TwoLinearPowersRewriting,Defined,eval,hm,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_01_01_02Rule005TwoLinearPowersRewriting,Defined,eval,hm,i2,i3,i4,factor,mul_zpow]

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_real_integer_exponents : rubi01_01_01_02Rule005TwoLinearPowersRewriting.Holds .real := rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_complex_integer_exponents : rubi01_01_01_02Rule005TwoLinearPowersRewriting.Holds .complex := rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingCopy_holds_real_integer_exponents : rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingCopy.Holds .real := rubi01_02_01_03Rule029TwoLinearPowersTimesQuadraticPowerRewritingCopy_holds_of_laws_integer_exponents FieldInterpretation.real

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.1.1.2 #1 when b (m + 2) ≠ 0 -/
def rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:1"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int (-1))))
  independent := ["a", "b", "c", "d", "m"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int 0)]
  priority := 7040
  description := "RUBI 1.1.1.2 #1 when b (m + 2) ≠ 0"
  provenance := Section01_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n:1" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.2 (a+b x)^m (c+d x)^n.m#1"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.2 #1** with `b (m + 2) ≠ 0`. -/
theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.conditions rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.body
      rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result := by
  intro env hc t hF
  have hbm : env "b" * (env "m" + 2) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 2))) (.int 0))
      (by simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq : env "a" * env "d" + -1 * env "b" * env "c" * (env "m" + 2) = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.var "m") (.int 2)))) (.int 0))
      (by simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, Defined, eval, hk] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmk]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.body ↔
      (k < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, Defined, eval, hk]
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result ↔
      (k + 1 < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, Defined, eval, hk1, Toolkit.toInt_neg_one, hbm]
  have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result =
      env "d" * w * (env "a" + env "b" * w) ^ (k + 1) * (env "b" * (env "m" + 2))⁻¹ := by
    intro w
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, eval, hk1, Toolkit.toInt_neg_one]
  have hEF : eval I (Function.update env "x" t) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.body =
      (env "a" + env "b" * t) ^ k * (env "c" + env "d" * t) := by
    simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, eval, hk]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 fun h => (hD w).1 hw (by omega)
  · have hne : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hne0 : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht h)
      · exact Or.inr (by omega)
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result) =
        fun w => env "d" * w * (env "a" + env "b" * w) ^ (k + 1) *
          (env "b" * (env "m" + 2))⁻¹ from funext hE]
    refine ((((hasDerivAt_id' t).const_mul (env "d")).mul (HasDerivAt.comp t
      (hasDerivAt_zpow (k + 1) _ hne)
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")))).mul_const _).congr_deriv ?_
    simp only [Function.comp_def]
    rw [add_sub_cancel_right, Toolkit.zpow_add_one_of _ _ hne0]
    rw [hmk] at hbm heq ⊢
    generalize (env "a" + env "b" * t) ^ k = P
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hbm]
    linear_combination P * heq

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.Holds .real :=
  rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.Holds .complex :=
  rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.2 #5: lowering `m` by 1. -/
theorem rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule006TwoLinearPowersReduction.conditions
      rubi01_01_01_02Rule006TwoLinearPowersReduction.body rubi01_01_01_02Rule006TwoLinearPowersReduction.result
      rubi01_01_01_02Rule006TwoLinearPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule006TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬2 * m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v)
    hba.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (c + d * t) (m + (-1)) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : 2 * m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule006TwoLinearPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Rule006TwoLinearPowersReduction.HoldsForAllExponents .complex :=
  rubi01_01_01_02Rule006TwoLinearPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #17: rewriting as the same integral. -/
theorem rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.conditions
      rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.body rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.result
      rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule017TwoLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #21: rewriting as the same integral. -/
theorem rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.conditions
      rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.body rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.result
      rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule021TwoLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.1.2 #22: rewriting as the same integral. -/
theorem rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.conditions
      rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.body rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.result
      rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_01_02Rule022TwoLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1112c19` with the condition `b ≠ 0`. -/
def rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_02Rule019TwoLinearPowersReduction with
    id := rubi01_01_01_02Rule019TwoLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .rat (.var "n"),
    .nint (.var "n"),
    .gt (.var "n") (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #19: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.result
      rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule019TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, -, -, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1112c20` with the condition `b c - a d ≠ 0`. -/
def rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_02Rule020TwoLinearPowersReduction with
    id := rubi01_01_01_02Rule020TwoLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .rat (.var "n"),
    .nint (.var "n"),
    .gt (.int 0) (.var "n")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #20: raising `m` by 1. -/
theorem rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.result
      rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule020TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, -, -, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_01_02Rule004LinearPowerTimesLinearClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.16.1 #1: the integral has one term when `a d = b c (m + 2)`. -/
theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.conditions
      rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.body
      rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hrel, hb, hm⟩ := hcs
  have hA0 := K.ne_zero _ _ hF.self_of_nhds
  refine ⟨⟨hF.mono fun x h => K.defined_add_one h, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  refine ((((hasDerivAt_id' t).const_mul d).mul (K.hasDerivAt_affine_pow_div
    (K.defined_add_one hF.self_of_nhds))).mul_const _).congr_deriv ?_
  have hc : c = a * d * (b * (m + 2))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero hb hm)]
    linear_combination -hrel
  rw [K.pow_add_one m hA0, hc]
  field_simp
  ring

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_real : rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_complex : rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_02Rule004LinearPowerTimesLinearClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #5: `(a + b x)^m (c + d x)^m = (a c + b d x^2)^m` when `b c + a d = 0`. -/
theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule005TwoLinearPowersRewriting.conditions rubi01_01_01_02Rule005TwoLinearPowersRewriting.body
      rubi01_01_01_02Rule005TwoLinearPowersRewriting.result rubi01_01_01_02Rule005TwoLinearPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule005TwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, h1, h2⟩ := hcs
  obtain ⟨hA, hC⟩ := hF
  have hs (x : 𝕜) : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * hrel
  have hp (x : 𝕜) := product a c b d x m h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨(hA.and hC).mono fun x h => (hp x h.1 h.2).1, fun Φ h3 => ?_⟩
  rwa [(hp t hA.self_of_nhds hC.self_of_nhds).2] at h3

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_real : rubi01_01_01_02Rule005TwoLinearPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_complex : rubi01_01_01_02Rule005TwoLinearPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_01_01_02Rule005TwoLinearPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_mul_pow_of_opposite_linears

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `rubi01_01_01_02Rule015OneOverTwoLinearsExpansion` for lines with different zeros. -/
def rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate : CalculusRule := {rubi01_01_01_02Rule015OneOverTwoLinearsExpansion with
  id := rubi01_01_01_02Rule015OneOverTwoLinearsExpansion.id ++ "Nondegenerate"
  conditions := rubi01_01_01_02Rule015OneOverTwoLinearsExpansion.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]}

/-- 1.1.1.2 #15: partial fractions. -/
theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.conditions rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.body
      rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.result rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate, rubi01_01_01_02Rule015OneOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, hd⟩ := hcs
  have h (x : 𝕜) (hx : (¬a + b * x = 0 ∧ ¬c + d * x = 0) ∨
      P.powDefined ((a + b * x) * (c + d * x)) (-1)) : a + b * x ≠ 0 ∧ c + d * x ≠ 0 :=
    hx.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  refine ⟨⟨hF.mono fun x hx => Or.inl (h x hx).1, hF.mono fun x hx => Or.inl (h x hx).2⟩,
    fun Φ h1 h2 => ⟨Or.inl hd, ?_⟩⟩
  obtain ⟨h3, h4⟩ := h t hF.self_of_nhds
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  generalize hu : a + b * t = u at *
  generalize hv : c + d * t = v at *
  generalize hw : b * c + -(a * d) = w at *
  field_simp
  subst hu hv hw
  ring

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_01_02Rule015OneOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_02Rule019TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Rule019TwoLinearPowersReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_02Rule019TwoLinearPowersReduction, rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_01_02Rule019TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule019TwoLinearPowersReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_02Rule019TwoLinearPowersReduction, rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.conditions rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.body rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.result rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H8, H9⟩ := hF
  have hz1 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := a + a * d / c * x) (e := (k1 : 𝕜)) (r := a ^ k1 * (c + d * x) ^ k1
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + a * d / c * x = a * (c + d * x) * c ^ (-1 : ℤ) by (field_simp), mul_zpow,
          mul_zpow, ← zpow_mul c, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn1 : a * d / c * d⁻¹ ≠ 0 := by
    rw [show a * d / c * d⁻¹ = (a) / (c) by (field_simp)]
    exact div_ne_zero (H2) (H5)
  have hp2 := L.pow_eq_of_zpow_eq (v := a * d / c * d⁻¹) (e := (k1 : 𝕜)) (r := a ^ k1 * (c ^ k1)⁻¹) k1 (hn1)
      (by ring) (by
      rw [show a * d / c * d⁻¹ = a * c ^ (-1 : ℤ) by (field_simp), mul_zpow, ← zpow_mul c,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hb1 : (c + d * x) ^ k1 = (c + d * x) ^ k1 := rfl
  have hp3 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n) (r := P.pow (c + d * x) n * (c + d
      * x) ^ k1) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨hp3.1, ⟨H6, hp2.1⟩, ?_⟩
  ring

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_real : rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_complex : rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting.HoldsForAllExponents .complex := rubi01_01_01_02Rule001FunctionTimesTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.conditions rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.body rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.result rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨hq1, ⟨H1, Hg1⟩, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : b = a * d / c := (eq_div_iff (H6)).2 (by linear_combination hq1)
  obtain ⟨H9, H10⟩ := hF
  have hc_1 : (∃ k : ℤ, m = k) ∨ (I.lt 0 (a * d / c * d⁻¹)) := by
    refine Or.inr ?_
    · rw [show a * d / c * d⁻¹ = (a * d / c * d⁻¹) by (field_simp)]
      exact Hg1
  have hs_1 : a + a * d / c * x = (a * d / c * d⁻¹) * ((c + d * x)) := by field_simp
  have hk1 := L.scale (a * d / c * d⁻¹) ((c + d * x)) m hc_1 (by rw [← hs_1]; exact H9)
  have hp1 : P.powDefined (a + a * d / c * x) m ∧ P.pow (a + a * d / c * x) m = P.pow (a * d / c
      * d⁻¹) m * P.pow (c + d * x) m :=
      ⟨H9, by rw [hs_1, hk1.2.2]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := m + n) (r := P.pow (c + d * x) m * P.pow (c + d
      * x) n) 1 1 0 hk1.2.1 H10
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨hp2.1, ⟨H7, hk1.1⟩, ?_⟩
  ring

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_real : rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_complex : rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting.HoldsForAllExponents .complex := rubi01_01_01_02Rule002FunctionTimesTwoLinearPowersRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule008TwoLinearPowersReduction.conditions rubi01_01_01_02Rule008TwoLinearPowersReduction.body rubi01_01_01_02Rule008TwoLinearPowersReduction.result rubi01_01_01_02Rule008TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule008TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule008TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 3 / 2 := by linear_combination hi1
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H6, H7⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 - 1) H6 (by push_cast; ring)
  have hz1 : b ^ (k1 - 2) = b ^ k1
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by
    rw [show -(b * c) / d + b * x = (-c + d * x) * (b / d) by (field_simp), h, zero_mul])
  have hz2 : (-c + d * x) ^ (k1 - 2) = (-c + d * x) ^ k1 * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz3 : d ^ (2 - k1) = (d ^ k1)⁻¹
      * d ^ 2 := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 2 (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (-(b * c) / d + b * x) ^ (k1 - 2) = b ^ k1 * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1
      * ((-c + d * x) ^ 2)⁻¹) * ((d ^ k1)⁻¹ * d ^ 2) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 2) = 2 - k1 by ring, hz1, hz2, hz3]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (-(b
      * c) / d + b * x) 2 * (b ^ k1 * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1 * ((-c + d * x) ^ 2)⁻¹)
      * ((d ^ k1)⁻¹ * d ^ 2))) (k1 - 2) H6
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k1 - 1) H7 (by push_cast; ring)
  have hz4 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz4
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) (k1 - 2) H7
      (by push_cast; ring) (by rw [hb2])
  have hz5 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz6 : (-c + d * x) ^ (k1 - 1) = (-c + d * x) ^ k1 * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz7 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb3 : (-(b * c) / d + b * x) ^ (k1 - 1) = b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d
      * x)⁻¹) * ((d ^ k1)⁻¹ * d) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz5, hz6, hz7]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 3 / 2 + 1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * b⁻¹
      * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (by rw [hb3])
  have hz8 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz8
  have hp4 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb4])
  have hp5 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 3 / 2 + 1 + -1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1
      * (b ^ 2)⁻¹ * ((-c + d * x) ^ k1 * ((-c + d * x) ^ 2)⁻¹) * ((d ^ k1)⁻¹
      * d ^ 2))) (k1 - 2) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H6))
      (by push_cast; ring) (by rw [hb1])
  have hp6 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 3 / 2 + 1 + -1) (r := I.root (c + d
      * x) 2 * ((c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹)) (k1 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : 2 * (k1 : 𝕜) - 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * (-(b * c) / d) * c * ((k1 : 𝕜) - 3 / 2 + 1) ≠ 0 := by
    rw [show 2 * (-(b * c) / d) * c * ((k1 : 𝕜) - 3 / 2 + 1) = ((-1) * b * (2 * (k1 : 𝕜) - 1)
        * c ^ 2) / (d) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn2))
        (pow_ne_zero _ H4)) (H5)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨hp3.1, hp4.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn4 : -c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn5 : (k1 : 𝕜) - 3 / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) - 3 / 2 + 1 = (1 / 2) * (2 * (k1 : 𝕜) - 1) by (field_simp; ring)]
    exact mul_ne_zero (by norm_num) (hn2)
  generalize I.root (-(b * c) / d + b * x) 2 = X1 at *
  generalize b ^ k1 = X2 at *
  generalize (-c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize I.root (c + d * x) 2 = X5 at *
  generalize (c + d * x) ^ k1 = X6 at *
  generalize eD1 : -c + d * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : (k1 : 𝕜) - 3 / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule008TwoLinearPowersReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Rule008TwoLinearPowersReduction.HoldsForAllExponents .complex := rubi01_01_01_02Rule008TwoLinearPowersReduction_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_01_01_02Rule023TwoLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_02Rule023TwoLinearPowersReduction with
  id := rubi01_01_01_02Rule023TwoLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_02Rule023TwoLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.result rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule023TwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨k1, hi1⟩, Ho1, H1, -, -, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -n + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := -n + (k1 : 𝕜) - 2 + 1) (r := P.pow (a + b
      * x) (-n + (k1 : 𝕜) - 2) * (a + b * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := -n + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (a + b
      * x) (-n + (k1 : 𝕜) - 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n - (k1 : 𝕜) + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : (b * c + -1 * a * d) * (-n + (k1 : 𝕜) - 2 + 1) ≠ 0 := by
    rw [show (b * c + -1 * a * d) * (-n + (k1 : 𝕜) - 2 + 1) = (n - (k1 : 𝕜) + 1) * (a * d - b
        * c) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : -n + (k1 : 𝕜) - 2 + 1 ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x) (-n + (k1 : 𝕜) - 2) = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : -n + (k1 : 𝕜) - 2 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_01_02Rule023TwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.conditions rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.body rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.result rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 9 4 (by decide) (by norm_num))
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := 5 * 4⁻¹) (r := P.pow (-(b * c) / d + b
      * x) (9 * 4⁻¹) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x) (e := 5 * 4⁻¹ + -1) (r := P.pow (-(b
      * c) / d + b * x) (9 * 4⁻¹) * ((-(b * c) / d + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (c + d * x) (1 * 4⁻¹)
      * (c + d * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := 5 * 4⁻¹) (r := P.pow (c + d * x) (1 * 4⁻¹) * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨Or.inr hp1.1, Or.inr hp4.1⟩,
      mul_ne_zero (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero ((L.pow.ne_zero _ _ H5)))) (mul_ne_zero
          ((L.pow_ne H6)) ((L.pow.ne_zero _ _ H6)))⟩, ⟨⟨⟨Or.inr hp1.1, Or.inr H6⟩, mul_ne_zero
          (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero
          ((L.pow.ne_zero _ _ H5))))) ((L.pow_ne H6))⟩, mul_ne_zero (by norm_num) (H2)⟩, ?_⟩
  have hx1 : P.pow (-(b * c) / d + b * x) (9 * 4⁻¹) ≠ 0 := (L.pow_ne H5)
  have hx2 : P.pow (c + d * x) (1 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hx3 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c + d * x) (1 * 4⁻¹) = X1 at *
  generalize P.pow (-(b * c) / d + b * x) (9 * 4⁻¹) = X2 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_real : rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_complex : rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.HoldsForAllExponents .complex := rubi01_01_01_02Rule024OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.conditions rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.body rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.result rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 4 (by decide) (by norm_num))
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by decide) (by norm_num))
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := 1 * 4⁻¹) (r := P.pow (-(b * c) / d + b
      * x) (5 * 4⁻¹) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := -(b * c) / d + b * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (-(b
      * c) / d + b * x) (5 * 4⁻¹) * ((-(b * c) / d + b * x) ^ 2)⁻¹) 1 (-2) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := 1 * 4⁻¹ + -1) (r := P.pow (c + d * x) (1 * 4⁻¹)
      * (c + d * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := 5 * 4⁻¹) (r := P.pow (c + d * x) (1 * 4⁻¹) * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨Or.inr H5, Or.inr hp4.1⟩,
      mul_ne_zero ((L.pow_ne H5)) (mul_ne_zero ((L.pow_ne H6)) ((L.pow.ne_zero _ _ H6)))⟩,
      ⟨⟨Or.inr hp1.1, Or.inr H6⟩,
      mul_ne_zero (mul_ne_zero (H2) (mul_ne_zero ((L.pow_ne H5)) (inv_ne_zero
          ((L.pow.ne_zero _ _ H5))))) ((L.pow_ne H6))⟩, ?_⟩
  have hx1 : P.pow (-(b * c) / d + b * x) (5 * 4⁻¹) ≠ 0 := (L.pow_ne H5)
  have hx2 : P.pow (c + d * x) (1 * 4⁻¹) ≠ 0 := (L.pow_ne H6)
  have hx3 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hx4 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (c + d * x) (1 * 4⁻¹) = X1 at *
  generalize P.pow (-(b * c) / d + b * x) (5 * 4⁻¹) = X2 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_real : rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_complex : rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction.HoldsForAllExponents .complex := rubi01_01_01_02Rule026OneOverProductOfFractionalPowerOfLinearAndFourthRootOfLinearReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule027TwoLinearPowersReduction.conditions rubi01_01_01_02Rule027TwoLinearPowersReduction.body rubi01_01_01_02Rule027TwoLinearPowersReduction.result rubi01_01_01_02Rule027TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule027TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule027TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, ⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, Hg2, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : n = (k2 : 𝕜) - 1 / 2 := by linear_combination hi2
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H5)).2 (by linear_combination hq1)
  obtain ⟨H7, H8⟩ := hF
  have hr1 := L.root_of_half _ _ k1 H7 (by ring)
  have hz1 : b ^ (k1 - 1) = b ^ k1
      * b⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn1 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by
    rw [show -(b * c) / d + b * x = (-c + d * x) * (b / d) by (field_simp), h, zero_mul])
  have hz2 : (-c + d * x) ^ (k1 - 1) = (-c + d * x) ^ k1 * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hz3 : d ^ (1 - k1) = (d ^ k1)⁻¹
      * d := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 1 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (-(b * c) / d + b * x) ^ (k1 - 1) = b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d
      * x)⁻¹) * ((d ^ k1)⁻¹ * d) := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * (k1 - 1) = 1 - k1 by ring, hz1, hz2, hz3]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (-(b
      * c) / d + b * x) 2 * (b ^ k1 * b⁻¹ * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) H7
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k2 H8 (by ring)
  have hz4 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k2 - 1) = (c + d * x) ^ k2 * (c + d * x)⁻¹ := hz4
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * (c + d * x)⁻¹)) (k2 - 1) H8
      (by push_cast; ring) (by rw [hb2])
  have hz5 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H5 (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb3 : (-(b * c) / d + b * x) ^ k1 = b ^ k1 * (-c + d * x) ^ k1 * (d ^ k1)⁻¹ := by
    rw [show -(b * c) / d + b * x = b * (-c + d * x) * d ^ (-1 : ℤ) by (field_simp), mul_zpow,
        mul_zpow, ← zpow_mul d, show (-1 : ℤ) * k1 = -k1 by ring, hz5]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 1 / 2 + 1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * (-c + d
      * x) ^ k1 * (d ^ k1)⁻¹)) k1 (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by ring) (by rw [hb3])
  have hp4 := L.pow_eq_of_half_integer_exponent (v := -(b * c) / d + b
      * x) (e := (k1 : 𝕜) - 1 / 2 + 1 + -1) (r := I.root (-(b * c) / d + b * x) 2 * (b ^ k1 * b⁻¹
      * ((-c + d * x) ^ k1 * (-c + d * x)⁻¹) * ((d ^ k1)⁻¹
      * d))) (k1 - 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (by rw [hb1])
  have hz6 : (c + d * x) ^ (k2 - 2) = (c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H8) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb4 : (c + d * x) ^ (k2 - 2) = (c + d * x) ^ k2 * ((c + d * x) ^ 2)⁻¹ := hz6
  have hp5 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + -1) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹)) (k2 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by rw [hb4])
  have hp6 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k2 : 𝕜) - 1 / 2 + -1 * 1) (r := I.root (c + d
      * x) 2 * ((c + d * x) ^ k2 * ((c + d
      * x) ^ 2)⁻¹)) (k2 - 2) (L.root_pow _ _ hr2 (L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by rw [hb4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : (k1 : 𝕜) + (k2 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Hg1 Hg2
      (by push_cast; linear_combination h)
  have hn3 : b * ((k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1) ≠ 0 := by
    rw [show b * ((k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1) = b
        * ((k1 : 𝕜) + (k2 : 𝕜)) by (field_simp; ring)]
    exact mul_ne_zero (H2) (hn2)
  have hn4 : (k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  refine ⟨⟨hp1.1, hp6.1⟩, ⟨⟨⟨hp3.1, hp2.1⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H5)
  have hn5 : -c + d * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.root (-(b * c) / d + b * x) 2 = X1 at *
  generalize b ^ k1 = X2 at *
  generalize (-c + d * x) ^ k1 = X3 at *
  generalize d ^ k1 = X4 at *
  generalize I.root (c + d * x) 2 = X5 at *
  generalize (c + d * x) ^ k2 = X6 at *
  generalize eD1 : -c + d * x = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : (k1 : 𝕜) - 1 / 2 + ((k2 : 𝕜) - 1 / 2) + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule027TwoLinearPowersReduction.HoldsForAllExponents .real := rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Rule027TwoLinearPowersReduction.HoldsForAllExponents .complex := rubi01_01_01_02Rule027TwoLinearPowersReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Instance: `a = b = d = 1`, `c = -1`, at `x = 2`. -/
theorem rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm_holds_real :
    rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.conditions
    rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.body rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.result
  have L := InterpretationLaws.real
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have rootTwo (u : ℝ) : FieldInterpretation.real.root u 2 = √u := real_root_two u
  have rootTwoDefined (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  have ar (u : ℝ) : FieldInterpretation.real.fn .arccosh u = Real.arcosh u := rfl
  have ad (u : ℝ) : FieldInterpretation.real.fnDefined .arccosh u ↔ 1 ≤ u := Iff.rfl
  simp only [rootTwo, rootTwoDefined, ar, ad, one_mul, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ha, ⟨_, hq⟩, b0, _, _⟩ := hc
  let q := d * b⁻¹
  have q0 : 0 < q := hq
  have bq : b * q = d := by dsimp only [q]; field_simp
  have C : c = -(q * a) := by
    apply (mul_left_cancel₀ b0)
    rw [mul_neg, ← mul_assoc, bq]
    linear_combination he
  have V (v : ℝ) : c + d * v = q * (b * v - a) := by
    rw [C, ← bq]; ring
  have hF' : ∀ᶠ v in 𝓝 t, a < b * v := hF.mono fun v h => by
    have v0 := right_ne_zero_of_mul h.2
    have vp := Real.sqrt_pos.1 (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm v0))
    rw [V] at vp
    exact sub_pos.1 (pos_of_mul_pos_right vp q0.le)
  have ht : a < b * t := hF'.self_of_nhds
  have hy (v : ℝ) (hv : a < b * v) : 1 < b * v * a⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ ha, one_mul]; exact hv
  have du : HasDerivAt (fun v => b * v * a⁻¹) (b * a⁻¹) t := by
    simpa using ((hasDerivAt_id' t).const_mul b).mul_const a⁻¹
  have D := ((Real.hasDerivAt_arcosh (hy t ht)).comp t du).mul_const (b * √q)⁻¹
  refine ⟨_, _, D, ?_, ?_⟩
  · have bt0 : 0 < b * t - a := sub_pos.2 ht
    have at0 : 0 < a + b * t := add_pos ha (ha.trans ht)
    have hh : (b * t * a⁻¹) ^ 2 - 1 = (a + b * t) * (b * t - a) / a ^ 2 := by
      field_simp [ha.ne']; ring
    rw [hh, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq ha.le, V, Real.sqrt_mul q0.le]
    have u0 : √(a + b * t) ≠ 0 := by positivity
    have v0 : √(b * t - a) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
    have q1 : √q ≠ 0 := Real.sqrt_ne_zero'.2 q0
    field_simp [u0, v0, q1, b0, ha.ne']
  · filter_upwards [hF'] with v hv
    refine ⟨?_, rfl⟩
    repeat' apply And.intro
    all_goals first | assumption | exact (hy v hv).le |
      exact mul_ne_zero b0 (Real.sqrt_ne_zero'.2 q0) | exact q0.le | exact ha.ne'

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Instance: `a = b = d = 1`, `c = -1`, at `x = 2`. -/
theorem rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm_holds_complex :
    rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.HoldsForAllExponents .complex := by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.conditions
    rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.body rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm.result
  have L := InterpretationLaws.complex
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_02Rule009OneOverTwoSqrtsOfLinearClosedForm,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have rootTwo (u : ℂ) : FieldInterpretation.complex.root u 2 = ComplexFunctions.sqrt u := rfl
  have rootTwoDefined (u : ℂ) : FieldInterpretation.complex.rootDefined u 2 ↔ u ∈ Complex.slitPlane ∨ u = 0 := and_iff_right intValue_complex_two
  have ar (u : ℂ) : FieldInterpretation.complex.fn .arccosh u = ComplexFunctions.arccosh u := rfl
  have ad (u : ℂ) : FieldInterpretation.complex.fnDefined .arccosh u ↔ u - 1 ∈ Complex.slitPlane := Iff.rfl
  simp only [rootTwo, rootTwoDefined, ar, ad, complex_lt_iff, Complex.zero_im, Complex.zero_re, one_mul, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨aim, arp⟩, ⟨_, qim, qrp⟩, b0, _, _⟩ := hc
  have ea : (a.re : ℂ) = a := by apply Complex.ext <;> simp [aim]
  let q := (d * b⁻¹).re
  have eq : (q : ℂ) = d * b⁻¹ := by apply Complex.ext <;> simp [q, qim]
  have hq : 0 < q := qrp
  have bq : (q : ℂ) * b = d := by rw [eq, mul_assoc, inv_mul_cancel₀ b0, mul_one]
  have C : c = -(q * a) := by
    apply (mul_left_cancel₀ b0)
    rw [mul_neg, ← mul_assoc, mul_comm b (q : ℂ), bq]
    linear_combination he
  have V (v : ℂ) : c + d * v = (q : ℂ) * (b * v - a) := by rw [C, ← bq]; ring
  have hF' : ∀ᶠ v in 𝓝 t, a + b * v ∈ Complex.slitPlane ∧ c + d * v ∈ Complex.slitPlane := hF.mono fun v h => by
    refine ⟨h.1.1.resolve_right ?_, h.1.2.resolve_right ?_⟩
    · rw [← complex_sqrt_eq_zero]
      exact left_ne_zero_of_mul h.2
    · rw [← complex_sqrt_eq_zero]
      exact right_ne_zero_of_mul h.2
  have H (v : ℂ) (hv : a + b * v ∈ Complex.slitPlane ∧ c + d * v ∈ Complex.slitPlane) :=
    linear_root_arccosh_slopes arp hq b0 (show (a.re : ℂ) + b * v ∈ Complex.slitPlane by simpa only [ea] using hv.1)
      (show (q : ℂ) * (b * v - (a.re : ℂ)) ∈ Complex.slitPlane by simpa only [ea, ← V] using hv.2)
  have ht := (H t hF'.self_of_nhds).2
  dsimp only at ht
  rw [ea, ← V, eq] at ht
  refine ⟨_, _, ht, rfl, ?_⟩
  filter_upwards [hF'] with v hv
  have zc := (H v hv).1
  rw [ea] at zc
  have sq0 : ComplexFunctions.sqrt (q : ℂ) ≠ 0 := by simp only [ne_eq, complex_sqrt_eq_zero]; exact_mod_cast hq.ne'
  refine ⟨?_, rfl⟩
  repeat' apply And.intro
  all_goals first | exact zc | exact eq ▸ Or.inl (Complex.ofReal_mem_slitPlane.2 hq) |
    exact mul_ne_zero b0 (eq ▸ sq0) | exact b0 | (rw [← ea]; exact_mod_cast arp.ne')

end OSR.Rubi
