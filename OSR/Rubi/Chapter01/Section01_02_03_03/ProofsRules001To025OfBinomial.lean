module

public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To067AndVersion4_16Rules011To012
public import OSR.Toolkit.LinearCombinationNear
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.General
import OSR.Toolkit.HalfPower
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq_some_iff _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;ring)
  constructor
  · intro z hz
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0] at sourceW
    normalise [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0]
    all_goals aesop

theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.Holds .real := by
  apply Section01.reciprocal_substitution_holds_real
  intro env guards t source
  rcases hn : intValue? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn] at H
  rcases hn2 : intValue? (env "n2") with _|jn2
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hn2] at H
  rcases hp : intValue? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hp] at H
  rcases hq : intValue? (env "q") with _|jq
  · have H := source.self_of_nhds
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,hq] at H
  have val := (intValue?_eq_some_iff _ _).1 hn
  have neg : jn<0 := by
    have H := (guards (.gt (.int 0) (.var "n")) (by simp [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution])).2.2
    have H : env "n" < 0 := by simpa [eval,FieldInterpretation.real] using H
    rw [val] at H
    exact_mod_cast H
  have en : intValue? (-env "n")=some (-jn) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;rfl)
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have it : intValue? (2:ℝ)=some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have eq2 : env "n2" = 2*env "n" := by
    have H := (guards (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution])).2.2
    simpa [eval] using H
  have eqj : jn2 = 2*jn := by
    have nv := (intValue?_eq_some_iff _ _).1 hn2
    rw [val,nv] at eq2
    exact_mod_cast eq2
  have enn : intValue? (-(2*env "n"))=some (-(2*jn)) := (intValue?_eq_some_iff _ _).2 (by rw [val];push_cast;ring)
  constructor
  · intro z hz
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn] at hz
    tauto
  · intro w w0 sourceW
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0] at sourceW
    normalise [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution,Defined,eval,FieldInterpretation.real,en,im,it,neg,zpow_neg,inv_zpow,hn,hn2,hp,hq,eqj,enn,w0]
    all_goals aesop

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

theorem Section01_02_03_03.real_toInt_neg_one : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-1)

theorem Section01_02_03_03.real_toInt_two : FieldInterpretation.real.toInt? (2 : ℝ) = some 2 := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real 2

theorem Section01_02_03_03.real_toInt_neg_two : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := by
  simpa using FieldInterpretation.toInt?_cast FieldInterpretation.real (-2)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "q"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 12131
  description := "RUBI 1.2.3.3 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:17" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Rubi.Section01_02_03_03.real_toInt_two _root_.OSR.Rubi.Section01_02_03_03.real_toInt_neg_one _root_.OSR.Rubi.Section01_02_03_03.real_toInt_neg_two

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.conditions rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.body rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.result rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))
    (rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hn] at h
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hq] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have eqv := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hrel
  have hn2 : FieldInterpretation.real.toInt? (env "n2") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hq1 : FieldInterpretation.real.toInt? (env "q"+1) = some (q+1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eqv]; push_cast; ring)
  have hlt := hcs (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate])
  have hlt' : q < -1 := by
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, eqv] at hlt
    exact_mod_cast hlt
  have hcond := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hcond
  obtain ⟨⟨⟨hd,he⟩,hnz⟩,hqz⟩ := hcond
  have hdom := hF.self_of_nhds
  simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hn,hq,hn2, show q < 0 by omega] at hdom
  have ht : n < 0 → t ≠ 0 := by tauto
  have hL : env "d" + env "e" * t ^ n ≠ 0 := by tauto
  have hOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (ht h); exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hd,he,hnz,hqz]
  · simp [IsDifferentiable, eval, Expr.varList, hn, hq1, hOk, hL,hd,he,hnz,hqz]
  · simp [Defined, eval, hn, hq1, hL,hd,he,hnz,hqz]
    exact ht
  · simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, IsDifferentiable, eval, Expr.varList, hn, hq1, hOk, hL]
  · simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hn, hq1,hL]
    exact ht
  · simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, eval, derivativeExpr, hn,hn2,hq,hq1,hn1,Toolkit.real_zpow_two_mul,zpow_add_one₀ hL]
    have hn' : n ≠ 0 := by intro hz; apply hnz; simp [en,hz]
    have ht' := Toolkit.real_zpow_add_neg_one_mul t n hn' ht
    field_simp [hd,he,hnz,hqz]
    rw [← ht']
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "c", "d", "e", "n", "n2", "q"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 12146
  description := "RUBI 1.2.3.3 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#18"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Rubi.Section01_02_03_03.real_toInt_two _root_.OSR.Rubi.Section01_02_03_03.real_toInt_neg_one _root_.OSR.Rubi.Section01_02_03_03.real_toInt_neg_two

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.body rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))
    (rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.integrals.head!.2) (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 1))) (.var "d")) (.pow (.var "e") (.int 2))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hn] at h
  rcases hq : FieldInterpretation.real.toInt? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hq] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have eqv := (FieldInterpretation.real.toInt?_eq _ _).mp hq
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hrel
  have hn2 : FieldInterpretation.real.toInt? (env "n2") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [hrel,en]; push_cast; ring)
  have hn1 : FieldInterpretation.real.toInt? (env "n" + -1) = some (n + -1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [en]; push_cast; ring)
  have hq1 : FieldInterpretation.real.toInt? (env "q"+1) = some (q+1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [eqv]; push_cast; ring)
  have hlt := hcs (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate])
  have hlt' : q < -1 := by
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, eqv] at hlt
    exact_mod_cast hlt
  have hcond := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hcond
  obtain ⟨⟨⟨hd,he⟩,hnz⟩,hqz⟩ := hcond
  have hdom := hF.self_of_nhds
  simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hn,hq,hn2, show q < 0 by omega] at hdom
  have ht : n < 0 → t ≠ 0 := by tauto
  have hL : env "d" + env "e" * t ^ n ≠ 0 := by tauto
  have hOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (ht h); exact Or.inr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hd,he,hnz,hqz]
  · simp [IsDifferentiable, eval, Expr.varList, hn, hq1, hOk, hL,hd,he,hnz,hqz]
  · simp [Defined, eval, hn, hq1, hL,hd,he,hnz,hqz]
    exact ht
  · simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, IsDifferentiable, eval, Expr.varList, hn, hq1, hOk, hL]
  · simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hn, hq1,hL]
    exact ht
  · simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, eval, derivativeExpr, hn,hn2,hq,hq1,hn1,Toolkit.real_zpow_two_mul,zpow_add_one₀ hL]
    have hn' : n ≠ 0 := by intro hz; apply hnz; simp [en,hz]
    have ht' := Toolkit.real_zpow_add_neg_one_mul t n hn' ht
    field_simp [hd,he,hnz,hqz]
    rw [← ht']
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction with NeQ[Multiply[e, Add[Multiply[n, Add[q, 2]], 1]], 0] (numerically checked) -/
def rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.var "n") (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "c", "d", "e", "n", "q", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int 0)]
  priority := 9035
  description := "rubi01_02_03_03Rule016BinomialPowerTimesBinomialReduction with NeQ[Multiply[e, Add[Multiply[n, Add[q, 2]], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:20" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#20"

/-- rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction with NeQ[Multiply[e, Add[Multiply[n, Add[q, 2]], 1]], 0] (numerically checked) -/
def rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "q", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int 0)]
  priority := 9068
  description := "rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReduction with NeQ[Multiply[e, Add[Multiply[n, Add[q, 2]], 1]], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:19" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#19"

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

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.3.3 #20** with `e (n (q + 2) + 1) ≠ 0`. -/
theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.conditions rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.body rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : env "e" * (env "n" * (env "q" + 2) + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkn] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hkn2 : I.toInt? (env "n2") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn2, hn]; push_cast; ring)
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkm, hkn] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkm1 : I.toInt? (env "q" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, hkn, hkn2, hkm] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkn, hkm]
    exact ⟨⟨h1', h2'⟩, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkn1, hkn, hkm1, Toolkit.toInt_neg_one]
    exact ⟨⟨fun h => h1' (by omega), h1', fun h => h2' (by omega)⟩,
      left_ne_zero_of_mul hW, right_ne_zero_of_mul hW⟩
  · simp only [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    set u := (env "e" * (env "n" * (env "q" + 2) + 1))⁻¹ with hu_def
    have hU : env "e" * (env "n" * (env "q" + 2) + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ j) ^ k *
        (env "a" * env "e" * (env "n" * (env "q" + 2) + 1) + -1 * env "c" * env "d" * (env "n" + 1) * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hkn, hkm]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.body =
        (env "d" + env "e" * t ^ j) ^ k * (env "a" + env "c" * t ^ (2 * j)) := by
      simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, eval, hkn, hkn2, hkm]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.result) =
        fun w => env "c" * w ^ (j + 1) * (env "d" + env "e" * w ^ j) ^ (k + 1) * u + u * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hkn1, hkn, hkm1, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hv : (env "d" + env "e" * t ^ j) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hv0 : (env "d" + env "e" * t ^ j) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "d" + env "e" * w ^ j) (env "e" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "e")).const_add (env "d")
    refine (((((hasDerivAt_zpow (j + 1) t hx1).const_mul (env "c")).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (k + 1) _ hv) hin)).mul_const u).add (hΦ'.const_mul u)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hx, Toolkit.zpow_add_one_of _ _ hv0,
      show t ^ (2 * j) = (t ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
    generalize (env "d" + env "e" * t ^ j) ^ k = Y
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ j = T at key ⊢
    clear_value u
    simp only [hn, hm] at hU ⊢
    push_cast
    linear_combination (Y * (env "a" + env "c" * T ^ 2)) * hU +
      (env "c" * u * T * ((k : 𝕜) + 1) * Y * env "e") * key

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.Holds .real :=
  rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.Holds .complex :=
  rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **1.2.3.3 #19** with `e (n (q + 2) + 1) ≠ 0`. -/
theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.conditions rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.body rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.result rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : env "e" * (env "n" * (env "q" + 2) + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.var "q") (.int 2))) (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hkn] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hkn2 : I.toInt? (env "n2") = some (2 * j) :=
    (I.toInt?_eq _ _).2 (by rw [hn2, hn]; push_cast; ring)
  rcases hkm : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hkm, hkn] at h
  have hm : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hkn1 : I.toInt? (env "n" + 1) = some (j + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hn]; push_cast; ring)
  have hkm1 : I.toInt? (env "q" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (k < 0 → (env "d" + env "e" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, hkn, hkn2, hkm] at h
    tauto
  have ht := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [Defined, eval, hkn, hkm]
    tauto
  · filter_upwards [hF] with w hw
    obtain ⟨h1', h2'⟩ := hD w hw
    simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hkn1, hkn, hkm1, Toolkit.toInt_neg_one]
    exact ⟨⟨fun h => h1' (by omega), h1', fun h => h2' (by omega)⟩,
      left_ne_zero_of_mul hW, right_ne_zero_of_mul hW⟩
  · simp only [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    set u := (env "e" * (env "n" * (env "q" + 2) + 1))⁻¹ with hu_def
    have hU : env "e" * (env "n" * (env "q" + 2) + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ j) ^ k *
        (env "a" * env "e" * (env "n" * (env "q" + 2) + 1) + -1 * (env "c" * env "d" * (env "n" + 1) + -1 * env "b" * env "e" * (env "n" * (env "q" + 2) + 1)) * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hkn, hkm]
      try ring
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.body =
        (env "d" + env "e" * t ^ j) ^ k * (env "a" + env "b" * t ^ j + env "c" * t ^ (2 * j)) := by
      simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, eval, hkn, hkn2, hkm]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.result) =
        fun w => env "c" * w ^ (j + 1) * (env "d" + env "e" * w ^ j) ^ (k + 1) * u + u * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hkn1, hkn, hkm1, Toolkit.toInt_neg_one, hu_def]
      try ring
    rw [hfun, hEF]
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hv : (env "d" + env "e" * t ^ j) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hv0 : (env "d" + env "e" * t ^ j) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have key : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht.1 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hin : HasDerivAt (fun w => env "d" + env "e" * w ^ j) (env "e" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "e")).const_add (env "d")
    refine (((((hasDerivAt_zpow (j + 1) t hx1).const_mul (env "c")).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (k + 1) _ hv) hin)).mul_const u).add (hΦ'.const_mul u)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hx, Toolkit.zpow_add_one_of _ _ hv0,
      show t ^ (2 * j) = (t ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
    generalize (env "d" + env "e" * t ^ j) ^ k = Y
    generalize t ^ (j - 1) = R at key ⊢
    generalize t ^ j = T at key ⊢
    clear_value u
    simp only [hn, hm] at hU ⊢
    push_cast
    linear_combination (Y * (env "a" + env "b" * T + env "c" * T ^ 2)) * hU +
      (env "c" * u * T * ((k : 𝕜) + 1) * Y * env "e") * key

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.Holds .real :=
  rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.Holds .complex :=
  rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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

/-- 1.2.3.3 #67 fails over `ℝ` at `a = -3`, `c = -3`, `d = -3`, `e = -3`, `n = 2`, `n2 = 4`, with
`1` for every other parameter: the integrand is defined near `x = 1`, and the result is not
defined at `x = 1`. -/
theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansion_not_holds_real : ¬rubi01_02_03_03Rule025BinomialOverTrinomialExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_02_03_03Rule025BinomialOverTrinomialExpansion h (by simp [rubi01_02_03_03Rule025BinomialOverTrinomialExpansion, List.lookup])
    (fun s => if s = "a" ∨ s = "c" ∨ s = "d" ∨ s = "e" then -3 else if s = "n" then 2 else if s =
      "n2" then 4 else 1)
    (by real_defined [rubi01_02_03_03Rule025BinomialOverTrinomialExpansion])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_03_03Rule025BinomialOverTrinomialExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_02_03_03Rule025BinomialOverTrinomialExpansion] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.3.3 #21: splitting into two integrals. -/
theorem rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule022BinomialOverBinomialExpansion.conditions
      rubi01_02_03_03Rule022BinomialOverBinomialExpansion.body rubi01_02_03_03Rule022BinomialOverBinomialExpansion.result
      rubi01_02_03_03Rule022BinomialOverBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule022BinomialOverBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd : (∀ᶠ x in 𝓝 t, P.powDefined x (2 * n)) ∧
      ∀ᶠ x in 𝓝 t, ¬a + c * P.pow x (2 * n) = 0 ∨ P.powDefined (a + c * P.pow x (2 * n)) (-1) := by
    rcases hcs with rfl | rfl
    · exact ⟨hbb, hbc⟩
    · exact ⟨hba.mono fun v hv =>
        (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hv hv (by push_cast; ring)).1,
        .of_forall fun v => .inl (by simpa using hbc0)⟩
  refine ⟨⟨hd, hba, hd⟩, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hs2 : P.pow t (2 * n) = P.pow t n ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  have hsq : c * P.pow t n2 = c * P.pow t n ^ 2 := by
    rcases hcs with he1 | hc0
    · rw [he1, hs2]
    · simp [hc0]
  rw [hsq] at hbc0 ⊢
  rw [hs2]
  clear hba hbb hbc h1 h2 hsq hs2 hcs hd
  generalize P.pow t n = W2 at *
  generalize hz3 : a + c * W2 ^ 2 = z3 at *
  field_simp

theorem rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_real : rubi01_02_03_03Rule022BinomialOverBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_complex : rubi01_02_03_03Rule022BinomialOverBinomialExpansion.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule022BinomialOverBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #19: the term in `x^(2 n)` is integrated by parts. -/
theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.conditions
      rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.body
      rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.result rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, -, he, hs⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, -, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  have hNi := hN.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_pow_div hNi.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => d + e * P.pow v n) hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (c * (e * (n * (q + 2) + 1))⁻¹)).add (hΦ.const_mul ((e * (n * (q + 2) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(double_and_negative_power_values K combine hn1).2.2.1, K.pow_add_one q hD0, K.pow_add_one n ht]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_real : rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_complex : rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule015BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #20: the term in `x^(2 n)` is integrated by parts, `b = 0`. -/
theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, he, hs⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  have hNi := hN.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((K.hasDerivAt_pow_div hNi.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => d + e * P.pow v n) hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (c * (e * (n * (q + 2) + 1))⁻¹)).add (hΦ.const_mul ((e * (n * (q + 2) + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(double_and_negative_power_values K combine hn1).2.2.1, K.pow_add_one q hD0, K.pow_add_one n ht]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule016BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #17: raising the exponent of `d + e x^n`. -/
theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.conditions
      rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.body
      rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.result rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, -, -, ⟨⟨hd, he2⟩, hn0⟩, hq⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, -, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have he : e ≠ 0 := fun h => he2 (by simp [h])
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_id' t).mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v n)
    hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (-((c * d ^ 2 + -(b * d * e) + a * e ^ 2) * (d * e ^ 2 * n * (q + 1))⁻¹))).add
      (hΦ.const_mul ((n * (q + 1) * d * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(double_and_negative_power_values K combine hn1).2.2.1, K.pow_add_one q hD0]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_real : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_complex : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #18: raising the exponent of `d + e x^n`, `b = 0`. -/
theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.conditions
      rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.body
      rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.result rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, -, ⟨⟨hd, he2⟩, hn0⟩, hq⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have he : e ≠ 0 := fun h => he2 (by simp [h])
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_id' t).mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v n)
    hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (-((c * d ^ 2 + a * e ^ 2) * (d * e ^ 2 * n * (q + 1))⁻¹))).add
      (hΦ.const_mul ((n * (q + 1) * d * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(double_and_negative_power_values K combine hn1).2.2.1, K.pow_add_one q hD0]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_real : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_complex : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- Release #3: the substitution `u = 1 / x`. -/
theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.body
      rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.result rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.integrals
      rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  simp only [e1, e2, e3, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + b * x ^ (-N) + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + b * x ^ (-N) + c * x ^ (-(2 * N))) t⁻¹ :=
      (((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul b).const_add a).add
        ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c)
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  have i2 := K.defined_intCast_nhds_of_ne_zero hi (-(2 * N))
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_real : rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_complex : rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule003BinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- Release #4: the substitution `u = 1 / x`. -/
theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.conditions rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.body
      rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.result rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.integrals
      rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule004TwoBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, ⟨N, hn⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e1 (x : 𝕜) : P.pow x (-(N : 𝕜)) = x ^ (-N) := by exact_mod_cast K.pow_int x (-N)
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  have e3 (x : 𝕜) : P.pow x (-(2 * (N : 𝕜))) = x ^ (-(2 * N)) := by
    exact_mod_cast K.pow_int x (-(2 * N))
  simp only [e1, e2, e3, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2, hQ⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  have hi : t⁻¹ ≠ 0 := inv_ne_zero ht
  have back (k : ℤ) : t⁻¹ ^ (-k) = t ^ k := by rw [inv_zpow, zpow_neg, inv_inv]
  have hD' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (d + e * x ^ (-N)) q := by
    have hc : ContinuousAt (fun x : 𝕜 => d + e * x ^ (-N)) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul e).const_add d
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hD.self_of_nhds))
  have hQ' : ∀ᶠ x in 𝓝 t⁻¹, P.powDefined (a + c * x ^ (-(2 * N))) p := by
    have hc : ContinuousAt (fun x : 𝕜 => a + c * x ^ (-(2 * N))) t⁻¹ :=
      ((continuousAt_zpow₀ _ _ (Or.inl hi)).const_mul c).const_add a
    exact hc.eventually (K.defined_nhds _ _ (by simpa only [back] using hQ.self_of_nhds))
  have i1 := K.defined_intCast_nhds_of_ne_zero hi (-N)
  have i2 := K.defined_intCast_nhds_of_ne_zero hi (-(2 * N))
  push_cast at i1 i2
  have h0 : ∀ᶠ x in 𝓝 t, x ≠ 0 := eventually_ne_nhds ht
  have h1 : ∀ᶠ x in 𝓝 t⁻¹, ¬x ^ 2 = 0 :=
    (eventually_ne_nhds hi).mono fun x hx => pow_ne_zero 2 hx
  refine ⟨⟨h0.mono fun x hx => Or.inl hx, by tauto, h1.mono fun x hx => Or.inl hx⟩,
    fun Φ hΦ => ?_⟩
  simp only [back] at hΦ
  convert (hΦ.comp t (hasDerivAt_inv ht)).neg using 1
  · rfl
  field_simp

theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_real : rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_complex : rubi01_02_03_03Rule004TwoBinomialPowersSubstitution.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule004TwoBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction_holds_complex : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction, rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction_holds_real : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction, rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction_holds_real_integer_exponents : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction, rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction_holds_complex : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction, rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction_holds_real : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction, rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction_holds_real_integer_exponents : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "e") (.int 2))) (.var "n")) (.app2 .add (.var "q") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction, rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h1 := h (.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h2 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h4 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      have h5 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) (L.pow_ne H8) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2) (2 * k1 + k2) 0 H8 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H12 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n
        * b + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H8))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + b * (P.pow x n)⁻¹ + a
      * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X1 at *; field_simp),
          mul_zpow, ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, ⟨hp3.1, hp4.1⟩, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H8))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k2 = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (X1 ^ 2 * c + X1 * b + a) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule001BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule002TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule002TwoBinomialPowersRewriting.body rubi01_02_03_03Rule002TwoBinomialPowersRewriting.result rubi01_02_03_03Rule002TwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule002TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1 + k2) = P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2 := zpow_eq_of_two_exponent_shift (m := k2) (n := k1) (L.pow_ne H7) 1 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := n * (2 * (k1 : 𝕜) + (k2 : 𝕜))) (r := P.pow x n ^ k2
      * (P.pow x n ^ k1) ^ 2) (2 * k1 + k2) 0 H7 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp6 := L.pow_eq_of_zpow_eq (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H7)
  have hn3 : e + d * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x n)⁻¹ = ((P.pow x n
        * e + d)) / (P.pow x n) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz2 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn3)
      (by ring) (by
      rw [show e + d * (P.pow x n)⁻¹ = (P.pow x n * e + d)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz2])
  have hn4 : c + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2
        * c + a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn2) (pow_ne_zero _ (L.pow_ne H7))
  have hz3 : P.pow x n ^ (-(2
      * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n ^ 2
      * c + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show c + a * (P.pow x n ^ 2)⁻¹ = (P.pow x n ^ 2 * c + a)
          * P.pow x n ^ (-2 : ℤ) by (generalize P.pow x n = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-2 : ℤ) * k1 = -(2 * k1) by ring, hz3])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp7.1⟩, hp4.1, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H7))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k2 = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * e + d) ^ k2 = X4 at *
  generalize (X1 ^ 2 * c + a) ^ k1 = X5 at *
  field_simp

theorem rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule002TwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule002TwoBinomialPowersRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule002TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.conditions rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.body rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.result rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, ⟨k1, rfl⟩, Hg1, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  exact ⟨⟨⟨H9, H10⟩, H9, H12⟩, rfl⟩

theorem rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_real : rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_complex : rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule011BinomialPowerTimesTrinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.conditions rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.body rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.result rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  exact ⟨⟨⟨H7, H8⟩, H9⟩, rfl⟩

theorem rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_real : rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_complex : rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule012BinomialPowerTimesBinomialRewriting_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.3 #65, with 2 d e^(-1) - b c^(-1) ≥ 0. -/
def rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.var "n"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2))) (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))) (.pow (.var "x") (.var "n"))) (.int (-1)))))]
  independent := ["d", "e", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.int 0),
    .or (.gt (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)) (.ge (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)),
    .or (.gt (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)) (.eq (.var "d") (.app2 .mul (.var "e") (.app2 .root (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.int 2)))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 0)]
  priority := 202761
  description := "RUBI 1.2.3.3 #65"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:65" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#65"

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.body rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.result rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, hq1, ⟨k1, hi1⟩, Hg1, -, -, H2, H3, H4, H5, H6, H7, ⟨H8, H9⟩, Hg2⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : c = a * e ^ 2 / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 4 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (2 * (k1 : 𝕜))) (r := (x ^ k1) ^ 4) (4
      * k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz2)
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)
      * 2⁻¹) (r := x ^ k1) k1 ((L.pow.ne_zero _ _ H10))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2] at H13 ⊢
  have hq_1 : (a * e ^ 2) * I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 ^ 2 = 2 * a
      * d * e - b * d ^ 2 := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp; ring
  have hn2 : (x ^ k1) ^ 4 * a * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2 ≠ 0 := fun h => H13 (by
    rw [show a + b * (x ^ k1) ^ 2 + a * e ^ 2 / d ^ 2 * (x ^ k1) ^ 4 = ((x ^ k1) ^ 4 * a
        * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2)
        * (1 / d ^ 2) by (generalize x ^ k1 = X1 at *; field_simp; ring), h, zero_mul])
  have hn3 : e ^ 2 * ((x ^ k1) ^ 4 * a * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2) ≠ 0 := by
    rw [show e ^ 2 * ((x ^ k1) ^ 4 * a * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2) = e ^ 2
        * ((x ^ k1) ^ 4 * a * e ^ 2 + (x ^ k1) ^ 2 * b * d ^ 2 + a * d ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero _ H3) (hn2)
  have hn4 : (x ^ k1) ^ 2 * e + x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 + d ≠ 0 := fun h => hn3 (by
    linear_combination (a * e ^ 2 * ((x ^ k1) ^ 2 * e - x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b
        * (a * e ^ 2 / d ^ 2)⁻¹) 2 + d)) * h + ((x ^ k1) ^ 2 * e ^ 2) * hq_1)
  have hn5 : d * e⁻¹ + I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
      * x ^ k1 + (x ^ k1) ^ 2 ≠ 0 := by
    rw [show d * e⁻¹ + I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
        * x ^ k1 + (x ^ k1) ^ 2 = (((x ^ k1) ^ 2 * e + x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b
        * (a * e ^ 2 / d ^ 2)⁻¹) 2 + d)) / (e) by (generalize I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X2 at *; generalize x ^ k1 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn4) (H3)
  have hn6 : (x ^ k1) ^ 2 * e - x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 + d ≠ 0 := fun h => hn3 (by
    linear_combination (a * e ^ 2 * ((x ^ k1) ^ 2 * e + x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b
        * (a * e ^ 2 / d ^ 2)⁻¹) 2 + d)) * h + ((x ^ k1) ^ 2 * e ^ 2) * hq_1)
  have hn7 : d * e⁻¹ + -1 * I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
      * x ^ k1 + (x ^ k1) ^ 2 ≠ 0 := by
    rw [show d * e⁻¹ + -1 * I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2
        * x ^ k1 + (x ^ k1) ^ 2 = (((x ^ k1) ^ 2 * e - x ^ k1 * e * I.root (2 * d * e⁻¹ + -1 * b
        * (a * e ^ 2 / d ^ 2)⁻¹) 2 + d)) / (e) by (generalize I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X2 at *; generalize x ^ k1 = X1 at *; field_simp; ring)]
    exact div_ne_zero (hn6) (H3)
  refine ⟨⟨⟨⟨⟨H3, ⟨⟨H3, H7⟩, (L.rootDefined_of_nonneg _ Hg2)⟩, hp3.1⟩, hp1.1⟩, hn5⟩, ⟨⟨H3, ⟨⟨H3, H7⟩,
      (L.rootDefined_of_nonneg _ Hg2)⟩, hp3.1⟩, hp1.1⟩, hn7⟩, ⟨mul_ne_zero (by norm_num) (H7),
      mul_ne_zero (by norm_num) (H7)⟩, ?_⟩
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  have hn8 : 2 * a * e - b * d ≠ 0 := fun h => H1 (by
    rw [show b ^ 2 + -1 * 4 * a * (a * e ^ 2 / d ^ 2) = (2 * a * e - b * d) * (((-1) * 2 * a
        * e - b * d) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hn9 : 2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹ ≠ 0 := by
    rw [show 2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹ = (d * (2 * a * e - b * d)) / (a
        * e ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (H2) (hn8)) (mul_ne_zero (H5) (pow_ne_zero _ H3))
  have hx2 : I.root (2 * d * e⁻¹ + -1 * b * (a
      * e ^ 2 / d ^ 2)⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) hn9)
  have hs1 : (a * e ^ 2) * I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 ^ 2 = d * (2
      * a * e - b * d) := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)]; field_simp; ring
  have hn10 : -d ^ 2 ≠ 0 := by
    rw [show -d ^ 2 = (-1) * d ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ H2)
  have hd1 : -d ^ 2 ≠ 0 := hn10
  generalize x ^ k1 = X1 at *
  generalize I.root (2 * d * e⁻¹ + -1 * b * (a * e ^ 2 / d ^ 2)⁻¹) 2 = X2 at *
  obtain rfl : b = ((-1) * 2 * a * d * e + a * e ^ 2
      * X2 ^ 2) / -d ^ 2 := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H6).1
  generalize eD1 : d * e⁻¹ + X2 * X1 + X1 ^ 2 = D1 at *
  generalize eD2 : d * e⁻¹ + -1 * X2 * X1 + X1 ^ 2 = D2 at *
  generalize eD3 : a + ((-1) * 2 * a * d * e + a * e ^ 2 * X2 ^ 2) / -d ^ 2 * X1 ^ 2 + a
      * e ^ 2 / d ^ 2 * X1 ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_complex : rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_03_03Rule023BinomialOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.conditions rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.body rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.result rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule024BinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, hq1, ⟨k1, hi1⟩, Hg1, Hg2, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = 2 * (k1 : 𝕜) := by linear_combination 2 * hi1
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (4 * k1) = (x ^ k1) ^ 4 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 4 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (2 * (k1 : 𝕜))) (r := (x ^ k1) ^ 4) (4
      * k1) (L.pow.ne_zero _ _ H10)
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2] at H11 ⊢
  have hq_1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ^ 2 = (-1) * 4 * a * c + b ^ 2 := by
    rw [L.root_sq _ ((L.root_of_pos _ Hg2).1)]; ring
  have hn1 : (x ^ k1) ^ 4 * c + (x ^ k1) ^ 2 * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * ((x ^ k1) ^ 4 * c + (x ^ k1) ^ 2 * b + a) ≠ 0 := by
    rw [show 4 * c * ((x ^ k1) ^ 4 * c + (x ^ k1) ^ 2 * b + a) = 4 * c * ((x ^ k1) ^ 4
        * c + (x ^ k1) ^ 2 * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * (x ^ k1) ^ 2 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * (x ^ k1) ^ 2 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * hq_1)
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * (x ^ k1) ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * (x ^ k1) ^ 2 = (1 / 2)
        * (2 * (x ^ k1) ^ 2 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * (x ^ k1) ^ 2 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * (x ^ k1) ^ 2 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * hq_1)
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * (x ^ k1) ^ 2 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * (x ^ k1) ^ 2 = (1 / 2) * (2
        * (x ^ k1) ^ 2 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  have hn7 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.root_of_pos _ Hg2).1 H1))
  refine ⟨⟨⟨⟨(L.root_of_pos _ Hg2).1, hp1.1⟩, hn4⟩, ⟨(L.root_of_pos _ Hg2).1, hp1.1⟩, hn6⟩,
      ⟨⟨(L.root_of_pos _ Hg2).1, hn7⟩, (L.root_of_pos _ Hg2).1, hn7⟩, ?_⟩
  have hx1 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx2 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 H1)
  have hs1 := L.root_sq _ ((L.root_of_pos _ Hg2).1)
  have hn8 : ((-1) * 4 * c) ≠ 0 := by
    rw [show ((-1) * 4 * c) = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H7)
  have hd1 : ((-1) * 4 * c) ≠ 0 := hn8
  generalize x ^ k1 = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H5).1
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * X1 ^ 2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * X1 ^ 2 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * X1 ^ 2 + c * X1 ^ 4 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_real : rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_complex : rubi01_02_03_03Rule024BinomialOverTrinomialExpansion.HoldsForAllExponents .complex := rubi01_02_03_03Rule024BinomialOverTrinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.body rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.result rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "b" = b, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, Ho1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := -1 * n + 1) (r := (P.pow x n)⁻¹ * x) (-1) 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := -1 * n + 1 + -1) (r := (P.pow x n)⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H11 ⊢
  have hp6 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1) (r := P.pow (b
      * P.pow x n + c * P.pow x n ^ 2) p * (b * P.pow x n + c * P.pow x n ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1 + -1) (r := P.pow (b
      * P.pow x n + c * P.pow x n ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  refine ⟨⟨⟨H8, hp1.1⟩, H11⟩, ⟨⟨⟨hp2.1, ⟨H8, hp1.1⟩, hp6.1⟩, mul_ne_zero (H7) (H1)⟩,
      mul_ne_zero (H7) (H1)⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (b * X1 + c * X1 ^ 2) p = X2 at *
  generalize eD1 : n * (2 * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.conditions rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.body rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.result rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "b" = b, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, Ho1, hq1, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : 2 * n ≠ 0 := by
    rw [show 2 * n = 2 * n by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : p = (-n - 1) / (2 * n) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n * ((-n - 1) / (2 * n) + 1)) (r := P.pow x n
      * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; field_simp; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n * ((-n - 1) / (2 * n) + 1) + -1) (r := P.pow x n
      * (x ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; field_simp; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H9 ⊢
  have hp7 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := (-n - 1) / (2
      * n) + 1) (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) ((-n - 1) / (2 * n)) * (b
      * P.pow x n + c * P.pow x n ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := (-n - 1) / (2
      * n) + 1 + -1) (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) ((-n - 1) / (2
      * n))) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn2 : n - 1 ≠ 0 := fun h => Ho1 ⟨-1, by
    rw [show (-n - 1) / (2 * n) = -1 by
      have h : -n - 1 = -1 * (2 * n) := by linear_combination 1 * h
      field_simp; linear_combination h]; push_cast; rfl⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : b * c * n * ((-n - 1) / (2 * n) + 1) * (P.pow x n * x⁻¹) ≠ 0 := by
    rw [show b * c * n * ((-n - 1) / (2 * n) + 1) * (P.pow x n * x⁻¹) = ((n - 1) * P.pow x n * b
        * c) / (2 * x) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) ((L.pow_ne H6))) (H4)) (H5))
        (mul_ne_zero (by norm_num) ((L.pow.ne_zero _ _ H6)))
  refine ⟨⟨hp6.1, ⟨H6, hp1.1⟩, hp7.1⟩, ⟨⟨⟨⟨H6, hp1.1⟩, hp7.1⟩, hp2.1, hn3⟩, H5⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hn4 : (-n - 1) / (2 * n) + 1 ≠ 0 := by
    rw [show (-n - 1) / (2 * n) + 1 = ((n - 1)) / (2 * n) by (field_simp; ring)]
    exact div_ne_zero (hn2) (mul_ne_zero (by norm_num) (H3))
  generalize P.pow x n = X1 at *
  generalize P.pow (b * X1 + c * X1 ^ 2) ((-n - 1) / (2 * n)) = X2 at *
  generalize eD1 : (-n - 1) / (2 * n) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_real : rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_complex : rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Rules with conditions as weak as the formula allows -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule021BinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule021BinomialOverBinomialExpansion.body rubi01_02_03_03Rule021BinomialOverBinomialExpansion.result rubi01_02_03_03Rule021BinomialOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule021BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨hc0, hq⟩, hq0⟩ := hc
  obtain ⟨hx, -, hF⟩ := hF
  rw [L.pow_two_mul hx] at hF ⊢
  have hs1 := L.root_sq _ hq
  have ha : a ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [hs1]; ring)
  generalize P.pow x n = X at *
  generalize I.root (-1 * a * c⁻¹) 2 = q at *
  have hs2 : c * q ^ 2 = -a := by rw [hs1]; field_simp
  have hf : a * (a + c * X ^ 2) = (a + c * q * X) * (a + -1 * c * q * X) := by
    linear_combination c * X ^ 2 * hs2
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (hf ▸ mul_ne_zero ha hF)
  refine ⟨⟨⟨⟨⟨hc0, hq⟩, hx⟩, hf1⟩, ⟨⟨hc0, hq⟩, hx⟩, hf2⟩, ⟨⟨hc0, hq⟩, hc0, hq⟩, ?_⟩
  have hv : a + c * X ^ 2 = a⁻¹ * ((a + c * q * X) * (a + -1 * c * q * X)) := by
    rw [← hf]; field_simp
  rw [hv]
  clear hf hv hF hs1
  generalize e1 : a + c * q * X = D1 at *
  generalize e2 : a + -1 * c * q * X = D2 at *
  field_simp
  subst e1 e2
  linear_combination (-2 * e * X) * hs2

theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_real : rubi01_02_03_03Rule021BinomialOverBinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_complex : rubi01_02_03_03Rule021BinomialOverBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_03_03Rule021BinomialOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule017BinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule017BinomialOverBinomialExpansion.body rubi01_02_03_03Rule017BinomialOverBinomialExpansion.result rubi01_02_03_03Rule017BinomialOverBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_03_03Rule017BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain rfl : n2 = 2 * n := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.pow_half_defined_and_pow_eq_sq H hx (by tauto)
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hT : a + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  generalize P.pow x (n * 2⁻¹) = X at *
  have h1 : I.rootDefined (2 * d * e) 2 := by tauto
  have hl : c ≠ 0 := by tauto
  have ho : e ≠ 0 := by tauto
  have he : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (2 * d * e) 2 = r at *
  have hf : e ^ 2 * (a + c * (X ^ 2) ^ 2) = c * ((d + r * X + e * X ^ 2) * (d + -1 * r * X + e * X ^ 2)) := by
    linear_combination -he + c * X ^ 2 * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1
    (right_ne_zero_of_mul (hf ▸ mul_ne_zero (pow_ne_zero 2 ho) hT))
  have h2l := mul_ne_zero two_ne_zero hl
  refine ⟨by tauto, by tauto, ?_⟩
  have hv' : a + c * (X ^ 2) ^ 2 = c * ((d + r * X + e * X ^ 2) * (d + -1 * r * X + e * X ^ 2)) * (e ^ 2)⁻¹ := by
    rw [← hf]; field_simp
  rw [hv']
  clear hf hv' hs1 h1 he hT h2l
  clear hc hv hF
  generalize e1 : d + r * X + e * X ^ 2 = D1 at *
  generalize e2 : d + -1 * r * X + e * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule017BinomialOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule017BinomialOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule017BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule017BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule018BinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule018BinomialOverBinomialExpansion.body rubi01_02_03_03Rule018BinomialOverBinomialExpansion.result rubi01_02_03_03Rule018BinomialOverBinomialExpansion.integrals := by
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_03_03Rule018BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain rfl : n2 = 2 * n := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.pow_half_defined_and_pow_eq_sq H hx (by tauto)
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hT : a + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  generalize P.pow x (n * 2⁻¹) = X at *
  have h1 : I.rootDefined (-2 * d * e) 2 := by tauto
  have hl : a ≠ 0 := by tauto
  have ho : d ≠ 0 := by tauto
  have he : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (-2 * d * e) 2 = r at *
  have hf : d ^ 2 * (a + c * (X ^ 2) ^ 2) = a * ((d + -1 * r * X + -1 * e * X ^ 2) * (d + r * X + -1 * e * X ^ 2)) := by
    linear_combination X ^ 4 * he + a * X ^ 2 * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1
    (right_ne_zero_of_mul (hf ▸ mul_ne_zero (pow_ne_zero 2 ho) hT))
  have h2l := mul_ne_zero two_ne_zero hl
  refine ⟨by tauto, by tauto, ?_⟩
  have hv' : a + c * (X ^ 2) ^ 2 = a * ((d + -1 * r * X + -1 * e * X ^ 2) * (d + r * X + -1 * e * X ^ 2)) * (d ^ 2)⁻¹ := by
    rw [← hf]; field_simp
  rw [hv']
  clear hf hv' h1 he hT h2l
  clear hc hv hF
  generalize e1 : d + -1 * r * X + -1 * e * X ^ 2 = D1 at *
  generalize e2 : d + r * X + -1 * e * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  linear_combination (-2 * X ^ 2) * hs1

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule018BinomialOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule018BinomialOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule018BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule018BinomialOverBinomialExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (N : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule019BinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule019BinomialOverBinomialExpansion.body rubi01_02_03_03Rule019BinomialOverBinomialExpansion.result rubi01_02_03_03Rule019BinomialOverBinomialExpansion.integrals := by
  have L := N.toInterpretationLaws
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_03_03Rule019BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain rfl : n2 = 2 * n := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.pow_half_defined_and_pow_eq_sq H hx (by tauto)
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hT : a + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  generalize P.pow x (n * 2⁻¹) = X at *
  have h4 : ¬∃ n : ℤ, (4 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬a * c⁻¹ = 0) :=
    InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by norm_num) (by norm_num)
  have hp : P.powDefined (a * c⁻¹) (4⁻¹) := hv.2.resolve_left h4
  have hc0 : c ≠ 0 := by tauto
  have h2 : I.rootDefined (2 : 𝕜) 2 := N.rootDefined_ofNat 2
  have hq0 := L.alg.ne_zero _ _ hp
  have hs0 := L.root_ne_zero h2 two_ne_zero
  have hs2 := L.root_sq _ h2
  have hq4 : P.pow (a * c⁻¹) (4⁻¹) ^ 4 = a * c⁻¹ := by
    have h := (L.alg.mul_int _ (4⁻¹) 4 hp).2
    rw [Int.cast_ofNat, inv_mul_cancel₀ (by norm_num), L.pow.pow_one] at h
    exact_mod_cast h.symm
  generalize P.pow (a * c⁻¹) (4⁻¹) = q at *
  generalize I.root (2 : 𝕜) 2 = s at *
  have hf : a + c * (X ^ 2) ^ 2 =
      c * ((q ^ 2 + -1 * s * q * X + X ^ 2) * (q ^ 2 + s * q * X + X ^ 2)) := by
    have h5 : a = c * q ^ 4 := by rw [hq4]; field_simp
    rw [h5]
    linear_combination c * q ^ 2 * X ^ 2 * hs2
  rw [hf] at hT ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hT)
  have hk : 2 * s * c * q ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs0) hc0) (pow_ne_zero 3 hq0)
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hT hs2 hq4 hk h4 h2 hp
  clear hc hv hF
  generalize e1 : q ^ 2 + -1 * s * q * X + X ^ 2 = D1 at *
  generalize e2 : q ^ 2 + s * q * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule019BinomialOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) root_defined_of_pow_defined_of_not_int_real⟩

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads rubi01_02_03_03Rule019BinomialOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule019BinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule019BinomialOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (N : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.conditions rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.body rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.result rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.integrals := by
  have L := N.toInterpretationLaws
  refine L.linear_combination_holds_of_defined_condition (by decide) fun env hc hv x hF => ?_
  simp only [rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "a" = a, env "c" = c at *
  have h6 : ¬∃ n : ℤ, (6 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬c * a⁻¹ = 0) :=
    InterpretationLaws.not_exists_int_and_of_not_dvd 1 6 (by norm_num) (by norm_num)
  have hp : P.powDefined (c * a⁻¹) (6⁻¹) := hv.2.resolve_left h6
  have ha : a ≠ 0 := by tauto
  have hT : a + c * x ^ 6 ≠ 0 := by tauto
  have h3 : I.rootDefined (3 : 𝕜) 2 := N.rootDefined_ofNat 3
  have hq0 := L.alg.ne_zero _ _ hp
  have ht := L.root_sq _ h3
  have hq6 : P.pow (c * a⁻¹) (6⁻¹) ^ 6 = c * a⁻¹ := by
    have h := (L.alg.mul_int _ (6⁻¹) 6 hp).2
    rw [Int.cast_ofNat, inv_mul_cancel₀ (by norm_num), L.pow.pow_one] at h
    exact_mod_cast h.symm
  generalize P.pow (c * a⁻¹) (6⁻¹) = q at *
  generalize I.root (3 : 𝕜) 2 = t at *
  have hf : a + c * x ^ 6 = a * ((1 + q ^ 2 * x ^ 2) * ((1 + -1 * t * q * x + q ^ 2 * x ^ 2) *
      (1 + t * q * x + q ^ 2 * x ^ 2))) := by
    have h5 : c = a * q ^ 6 := by rw [hq6]; field_simp
    rw [h5]
    linear_combination a * q ^ 2 * x ^ 2 * (1 + q ^ 2 * x ^ 2) * ht
  rw [hf] at hT ⊢
  obtain ⟨hf0, hf12⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hT)
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 hf12
  have hk1 : 3 * a * q ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 2 hq0)
  have hk2 : 6 * a * q ^ 2 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) (pow_ne_zero 2 hq0)
  refine ⟨by tauto, by tauto, ?_⟩
  have hN : d + e * x ^ 3 = (6 * q ^ 2)⁻¹ * (2 * (q ^ 2 * d + -1 * e * x) *
      ((1 + -1 * t * q * x + q ^ 2 * x ^ 2) * (1 + t * q * x + q ^ 2 * x ^ 2)) +
      (1 + q ^ 2 * x ^ 2) * ((2 * q ^ 2 * d + -1 * (t * q ^ 3 * d + -1 * e) * x) *
        (1 + t * q * x + q ^ 2 * x ^ 2) + (2 * q ^ 2 * d + (t * q ^ 3 * d + e) * x) *
          (1 + -1 * t * q * x + q ^ 2 * x ^ 2))) := by
    rw [eq_inv_mul_iff_mul_eq₀ (mul_ne_zero (by norm_num) (pow_ne_zero 2 hq0))]
    linear_combination (2 * q ^ 4 * d * x ^ 2 - 2 * e * q ^ 2 * x ^ 3 +
      2 * q ^ 4 * d * x ^ 2 * (1 + q ^ 2 * x ^ 2)) * ht
  rw [hN]
  clear hc hv hF hf hN hT hf12 hq6 ht h3 h6 hp hk1 hk2
  generalize 1 + q ^ 2 * x ^ 2 = D0 at *
  generalize 1 + -1 * t * q * x + q ^ 2 * x ^ 2 = D1 at *
  generalize 1 + t * q * x + q ^ 2 * x ^ 2 = D2 at *
  generalize q ^ 2 * d + -1 * e * x = N0 at *
  generalize 2 * q ^ 2 * d + -1 * (t * q ^ 3 * d + -1 * e) * x = N1 at *
  generalize 2 * q ^ 2 * d + (t * q ^ 3 * d + e) * x = N2 at *
  field_simp
  ring

theorem rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩

theorem rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion.heads], fun E _ =>
    rubi01_02_03_03Rule020CubicBinomialOverBinomialExpansion_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩

end

end OSR.Rubi
