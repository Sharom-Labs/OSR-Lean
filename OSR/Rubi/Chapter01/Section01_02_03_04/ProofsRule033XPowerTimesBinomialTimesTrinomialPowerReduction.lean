module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules027To038OfXPowerTimesBinomialTimesPower
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_02.Lemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.SymbolicDerivative.TwoIntegrals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.ConditionHoldsWithPowers _root_.OSR.FractionalPower.DefinedWithPowers _root_.OSR.FractionalPower.evalWithPowers _root_.OSR.FractionalPower.PowerExtension.real _root_.OSR.FractionalPower.PowerExtension.complex _root_.OSR.FieldInterpretation.real
  _root_.OSR.FieldInterpretation.complex Function.update _root_.OSR.Toolkit.variableTimesPowerMOfF _root_.OSR.Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  _root_.OSR.Toolkit.powerPOfTrinomialInXPowerN _root_.OSR.Toolkit.xPower _root_.OSR.Toolkit.mPlusNExpression

/-- 1.2.3.4 #35 with the numerator split: at `f = -1`, `m = 1/2` and `x = -1` the integrand is
defined, but the first integral contains `x^(1/2)`. -/
theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_not_holds_real : ¬rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "f" then -1 else if s = "m" then 1/2 else if s = "b" then
    1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then -2 else 0
  have hcs : ∀ c ∈ rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env]
    exact ⟨⟨1, (intValue?_eq_some_iff _ _).2 (by simp)⟩, -2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.body := by
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨Section01_02.eventually_neg_near_neg_one.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, -2, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env] at hI
  exact hI.1.elim (by norm_num) (Section01.not_int_of_int_mul_eq_of_not_dvd (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_not_holds_off_all_cuts : ¬rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.HoldsOffAllCuts .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "f" then -1 else if s = "m" then 1/2 else if s = "b" then
    1 else if s = "n" then 1 else if s = "n2" then 2 else if s = "p" then -2 else 0
  have hcs : ∀ c ∈ rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env]
    exact ⟨⟨1, (intValue?_eq_some_iff _ _).2 (by simp)⟩, -2, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.body := by
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨⟨Section01_02.eventually_neg_mem_slitPlane_near_neg_one.mono fun x hx => Or.inl hx, hne.mono fun x hx => Or.inr
      ⟨hx, 1, by norm_num⟩⟩,
      ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
        hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩⟩,
      hne.mono fun x hx => Or.inr ⟨hx, -2, by norm_num⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, env] at hI
  exact hI.1.elim Section01.neg_one_not_mem_slitPlane (Section01.not_int_of_int_mul_eq_of_not_dvd (1) 2 (by norm_num) (by norm_num))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:35"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.var "c")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e")))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .int (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 12168
  description := "RUBI 1.2.3.4 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:35" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#35"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "exponentCast" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "domainConjunct" : tactic =>
  `(tactic| first | assumption | omega | (apply Or.inr; omega) | (apply Or.inl; assumption))
local macro "nonzeroExponent" : tactic =>
  `(tactic| first | omega | (intro h; subst_vars; simp_all))

set_option maxHeartbeats 1600000 in
theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.conditions rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.body rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.result) (rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hrel
  have hn2 : FieldInterpretation.real.toInt? (env "n2") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : FieldInterpretation.real.toInt? (env "p" + (1)) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx1 : FieldInterpretation.real.toInt? ((2) * env "n") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : FieldInterpretation.real.toInt? (env "m" + (1)) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx3 : FieldInterpretation.real.toInt? ((env "m" + (1)) + (-1)) = some (m) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; exponentCast)
  have hx4 : FieldInterpretation.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx5 : FieldInterpretation.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx6 : FieldInterpretation.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at guard3
  have bound3 : p < (-1) := by exact_mod_cast guard3
  have guard5 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at guard5
  have hdom := hF.self_of_nhds
  trinomialSimp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "f" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "f"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "f" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "f" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, IsDifferentiable, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, IsDifferentiable, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, derivativeExpr, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ m hscaleOk]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [zpow_two_mul_sub_one_eq_mul]
    generalize (env "f"*t)^m = M
    generalize (env "a" + env "b"*t^n + env "c"*(t^n)^2)^p = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    have hDelta : env "b"^2 + -(4*env "a"*env "c") ≠ 0 := by assumption
    field_simp
    ring_nf at hDelta ⊢
    field_simp (disch := first | assumption | (intro h; apply hDelta; linear_combination h))
    ring1

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

set_option maxHeartbeats 600000 in
theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_holds_of_laws_integer_exponents (C : DerivativeLaws I) (cs : List Condition) :
    ReductionHolds I "x" cs rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.body rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.result rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.integrals := by
  refine two_integral_expansion_holds_of_pointwise_eq C _ (Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN (.var "m")) (Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN Toolkit.mPlusNExpression)
    (Toolkit.variableTimesPowerMOfF "d") (Toolkit.variableTimesPowerMOfF "e") (by decide) (by decide) ?_
  intro env _ t hF
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, Toolkit.powerPOfTrinomialInXPowerN, Toolkit.xPower, Defined, eval, hm] at h
  rcases hn : I.toInt? (env "n") with _ | n
  · simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, Toolkit.powerPOfTrinomialInXPowerN, Toolkit.xPower, Defined, eval, hn] at h
  rcases hn2 : I.toInt? (env "n2") with _ | n2
  · simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, Toolkit.powerPOfTrinomialInXPowerN, Toolkit.xPower, Defined, eval, hn2] at h
  rcases hp : I.toInt? (env "p") with _ | p
  · simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, Toolkit.powerPOfTrinomialInXPowerN, Toolkit.xPower, Defined, eval, hp] at h
  have sum : I.toInt? (env "m" + env "n") = some (m+n) :=
    (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp hm, (I.toInt?_eq _ _).mp hn]; simp)
  norm_num [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, Toolkit.powerPOfTrinomialInXPowerN, Toolkit.xPower, Defined, eval, hm, hn, hn2, hp] at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator, Toolkit.powerPOfTrinomialInXPowerN, Toolkit.xPower, Toolkit.variableTimesPowerMOfF, Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN, Toolkit.mPlusNExpression, Defined, IsDifferentiable, eval, Expr.varList,
    hm, hn, hn2, hp, sum]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_add_of_defined _ m n (by grind) (by grind), mul_zpow]
  ring

theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_holds_real_integer_exponents : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.Holds .real :=
  rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.real rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.conditions

theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_holds_complex_integer_exponents : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.Holds .complex :=
  rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator_holds_of_laws_integer_exponents DerivativeLaws.complex rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionSplitNumerator.conditions

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #35: raising the exponent of the trinomial. -/
theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.body
      rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, ⟨⟨⟨ha, -⟩, hN0⟩, hp⟩, hr⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (1) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXr hQi
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hXr.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_zpow_trinomial a b c N ht))).mul
    (Toolkit.hasDerivAt_const_add_mul_zpow (d * (b ^ 2 + -(2 * a * c)) + -(a * b * e)) ((b * d + -(2 * a * e)) * c)
      N ht)).const_mul (-(a * f * N * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul ((a * N * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_eq_pow_mul_zpow (1) hX0 (show m + 1 = m + ((1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_one, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  generalize hs : b ^ 2 + -(4 * a * c) = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction_holds_complex : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction, rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h4 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h5 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction_holds_real : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction, rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h4 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h5 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction, rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h4 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h5 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "f") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_04Rule033XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_real_integer_exponents
