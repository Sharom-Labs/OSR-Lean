module

public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To067AndVersion4_16Rules011To012
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.Provenance
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.SymDeriv
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.HalfPower
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:26"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d"))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e"))) (.var "c")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.var "p")) (.var "n")) (.int 1)) (.var "d")) (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "b")) (.var "e"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.int 2) (.var "n"))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.int 3) (.var "n"))) (.int 1)) (.app2 .add (.app2 .mul (.var "d") (.var "b")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "e")))) (.var "c")) (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 12186
  description := "RUBI 1.2.3.3 #26"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:26" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#26"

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
theorem rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.conditions rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.body rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.result) (rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hrel
  have hn2 : FieldInterpretation.real.toInt? (env "n2") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : FieldInterpretation.real.toInt? (env "p" + (1)) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx1 : FieldInterpretation.real.toInt? ((2) * env "n") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : FieldInterpretation.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx3 : FieldInterpretation.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx4 : FieldInterpretation.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard2 := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at guard2
  have bound2 : p < (-1) := by exact_mod_cast guard2
  have guard3 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at guard3
  have hdom := hF.self_of_nhds
  trinomialSimp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, Defined, eval, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, _root_.OSR.Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, _root_.OSR.Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, IsDifferentiable, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, _root_.OSR.Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, _root_.OSR.Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, IsDifferentiable, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, _root_.OSR.Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, _root_.OSR.Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, derivativeExpr, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, _root_.OSR.Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [zpow_two_mul_sub_one_eq_mul]
    generalize (env "a" + env "b"*t^n + env "c"*(t^n)^2)^p = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← _root_.OSR.Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    have hDelta : env "b"^2 + -(4*env "a"*env "c") ≠ 0 := by assumption
    field_simp
    ring_nf at hDelta ⊢
    field_simp (disch := first | assumption | (intro h; apply hDelta; linear_combination h))
    ring1

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section01_02_03_03.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction with NeQ[Multiply[2, a, n, Add[p, 1]], 0] -/
def rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.int 2) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.var "p")) (.app2 .mul (.int 3) (.var "n"))) (.int 1))) (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "p"), .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9201
  description := "rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction with NeQ[Multiply[2, a, n, Add[p, 1]], 0]"
  provenance := Section01_02_03_03.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:27" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#27"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.conditions rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.body rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.result rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.integrals := by
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have gp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, Defined, eval, hk_n, hk_p] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : q < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    have h' : I.lt ((q : ℚ) : 𝕜) ((((-1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using gp
    exact_mod_cast (hlt _ _).1 h'
  have hj0 : j ≠ 0 := by intro h; simp [h_n, h] at hA0
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.body → (j < 0 → w ≠ 0) ∧ (env "a" + env "c" * (w ^ j) ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, Defined, eval, hk_n, hk_p, e2, e2', hsq] at h
    first | exact ⟨h.1, h.2.2 (by omega)⟩ | exact ⟨h.1.1, h.2.2 (by omega)⟩ | (trace_state; sorry)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [Defined, eval, hk_n, ep1, e2, e2', hsq, Toolkit.toInt_two]
    exact ⟨h1, fun h => h1 (by omega), fun _ => h2⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2⟩ := hBody w hw
    simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_n, ep1, e2, e2', hsq, Toolkit.toInt_two, Toolkit.toInt_neg_one, hA0]
    exact ⟨h1, fun h => h1 (by omega), fun _ => h2⟩
  · simp only [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨ht0, hQ0⟩ := hBody t hF.self_of_nhds
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht0 h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * (2 * env "n" * env "p" + 2 * env "n" + 1) + env "e" * (2 * env "n" * env "p" + 3 * env "n" + 1) * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ (q + 1)) t := by
      convert hΦ using 1
      simp [eval, hk_n, ep1, e2, e2', hsq, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.body = (env "d" + env "e" * t ^ j) * (env "a" + env "c" * (t ^ j) ^ 2) ^ q := by
      simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, eval, hk_n, hk_p, e2, e2', hsq]
    set W := (2 * env "a" * env "n" * (env "p" + 1))⁻¹ with hW_def
    have hWW : 2 * env "a" * env "n" * (env "p" + 1) * W = 1 := by
      rw [hW_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.result) =
        fun w => -1 * w * (env "d" + env "e" * w ^ j) * (env "a" + env "c" * (w ^ j) ^ 2) ^ (q + 1) * W + 1 * W * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, hk_n, ep1, e2, e2', hsq, Toolkit.toInt_two, Toolkit.toInt_neg_one, hW_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hY := hasDerivAt_zpow j t hx
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w ^ j)) (env "e" * ((j : 𝕜) * t ^ (j - 1))) t := (hY.const_mul _).const_add _
    have hQd : HasDerivAt (fun w => (env "a" + env "c" * (w ^ j) ^ 2)) (env "c" * (2 * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t := by
      have := ((hY.pow 2).const_mul (env "c")).const_add (env "a")
      convert this using 1
      try (push_cast; ring)
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ (Or.inl hQ0)) hQd
    have hX : HasDerivAt (fun w : 𝕜 => -1 * w) (-1 * 1) t := (hasDerivAt_id' t).const_mul _
    refine ((((hX.mul hDd).mul hQp).mul_const W).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    have k1 : (j : 𝕜) * t ^ (j - 1) * t = (j : 𝕜) * t ^ j := by
      rcases em (j = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ j - 1 := by
          by_cases h : j < 0
          · exact Or.inl (ht0 h)
          · exact Or.inr (by omega)
        rw [show t ^ j = t ^ (j - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    rw [zpow_add_one₀ hQ0]
    generalize (env "a" + env "c" * (t ^ j) ^ 2) ^ q = Qp
    generalize t ^ (j - 1) = T1 at k1 ⊢
    generalize t ^ j = Y at k1 ⊢
    clear_value W
    simp only [h_n, h_p] at hWW ⊢
    norm_num
    linear_combination (Qp * (Y * env "e" + env "d")) * hWW +
      (-Qp * W * (2 * Y ^ 2 * env "c" * env "e" * (q : 𝕜) + 3 * Y ^ 2 * env "c" * env "e" + 2 * Y * env "c" * env "d" * (q : 𝕜) + 2 * Y * env "c" * env "d" + env "a" * env "e")) * k1

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.Holds .real := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.Holds .complex := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hc t hF
  have hmn : env "mn" = -1 * env "n" := by
    have h := hc (.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))) (by simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting]); simpa [Condition.Holds, Defined, eval] using h
  have hmn2 : env "mn2" = 2 * env "mn" := by
    have h := hc (.eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn"))) (by simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn : I.toInt? (env "mn") = some (-j) := (I.toInt?_eq _ _).2 (by rw [hmn, h_n]; push_cast; ring)
  have emn2 : I.toInt? (env "mn2") = some (-(2 * j)) := (I.toInt?_eq _ _).2 (by rw [hmn2, hmn, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-2 * env "n" * env "p") = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(2 * env "n" * env "p")) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn2 : I.toInt? (-(env "n" * env "p" * 2)) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn3 : I.toInt? (-(2 * (env "n" * env "p"))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn4 : I.toInt? (-(env "n" * (env "p" * 2))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * (w ^ (2 * j))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, hk_n, hk_p, hk_q, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "b" * (w ^ j)⁻¹ + env "c" * (w ^ (2 * j))⁻¹ = (w ^ (2 * j))⁻¹ * (env "c" + env "b" * w ^ j + env "a" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have hQ : k < 0 → env "c" + env "b" * w ^ j + env "a" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2] | (trace_state; sorry)
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two, hw0, hQ, h2]
      first | done | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, eval, hk_n, hk_p, hk_q, emn, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1) | (trace_state; sorry)
    rw [hfun, heq]
    simpa [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting] using hΦ

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_03_03Rule050TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule050TwoBinomialPowersRewriting.body rubi01_02_03_03Rule050TwoBinomialPowersRewriting.result rubi01_02_03_03Rule050TwoBinomialPowersRewriting.integrals := by
  intro env hc t hF
  have hmn2 : env "mn2" = -2 * env "n" := by
    have h := hc (.eq (.var "mn2") (.app2 .mul (.int (-2)) (.var "n"))) (by simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p] at h
  rcases hk_q : I.toInt? (env "q") with _ | l
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have emn2 : I.toInt? (env "mn2") = some (-(2 * j)) := (I.toInt?_eq _ _).2 (by rw [hmn2, h_n]; push_cast; ring)
  have e2n : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have esn0 : I.toInt? (-2 * env "n" * env "p") = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn1 : I.toInt? (-(2 * env "n" * env "p")) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn2 : I.toInt? (-(env "n" * env "p" * 2)) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn3 : I.toInt? (-(2 * (env "n" * env "p"))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have esn4 : I.toInt? (-(env "n" * (env "p" * 2))) = some (-(2 * j * k)) := (I.toInt?_eq _ _).2 (by rw [h_n, h_p]; push_cast; ring)
  have e0 : I.toInt? (0 : 𝕜) = some 0 := (I.toInt?_eq _ _).2 (by simp)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_03Rule050TwoBinomialPowersRewriting.body →
      (j ≠ 0 → w ≠ 0) ∧ (l < 0 → env "d" + env "e" * w ^ j ≠ 0) ∧ (k < 0 → env "a" + env "c" * (w ^ (2 * j))⁻¹ ≠ 0) := by
    intro w h
    simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, hk_n, hk_p, hk_q, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two] at h
    refine ⟨fun hj => ?_, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hj with hj' | hj' <;> simp_all
    all_goals simp_all
  have hPQ : ∀ w : 𝕜, (j ≠ 0 → w ≠ 0) → env "a" + env "c" * (w ^ (2 * j))⁻¹ = (w ^ (2 * j))⁻¹ * (env "c" + env "a" * w ^ (2 * j)) := by
    intro w hw
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp; ring
    · have hw0 := hw hj
      have hy : w ^ j ≠ 0 := zpow_ne_zero _ hw0
      rw [show w ^ (2 * j) = (w ^ j) ^ 2 by rw [mul_comm, zpow_mul]; norm_cast]
      generalize w ^ j = y at hy ⊢
      field_simp
      ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have hQ : k < 0 → env "c" + env "a" * w ^ (2 * j) ≠ 0 := by
      intro hk h0; apply h3 hk; rw [hPQ w h1, h0, mul_zero]
    rcases eq_or_ne j 0 with hj | hj
    · subst hj; simp [Defined, eval, hk_n, hk_p, hk_q, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two, h_n, h_p, FieldInterpretation.toInt?_cast] at hQ h2 ⊢
      first | done | simp (config := {contextual := true}) [hQ, h2] | (trace_state; sorry)
    · have hw0 := h1 hj
      simp (config := {contextual := true}) [Defined, eval, hk_n, hk_p, hk_q, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two, hw0, hQ, h2]
      first | done | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, -, -⟩ := hBody t hF.self_of_nhds
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_03Rule050TwoBinomialPowersRewriting.integrals.map (·.1)) Φ "x" w) rubi01_02_03_03Rule050TwoBinomialPowersRewriting.result) = Φ "I1" := by
      funext w; simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, eval, assignmentWithIntegralValues]
    have heq : eval I (Function.update env "x" t) rubi01_02_03_03Rule050TwoBinomialPowersRewriting.body =
        eval I (Function.update env "x" t) (rubi01_02_03_03Rule050TwoBinomialPowersRewriting.integrals.head!).2 := by
      simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, eval, hk_n, hk_p, hk_q, emn2, e2n, esn0, esn1, esn2, esn3, esn4, e0, Toolkit.toInt_two]
      rw [hPQ t h1, mul_zpow, inv_zpow, ← zpow_mul]
      rcases eq_or_ne j 0 with hj | hj
      · subst hj; simp [h_n, h_p, e0]
      · have ht0 := h1 hj
        first | ring1 | (rw [zpow_add₀ ht0, zpow_neg]; ring1) | (rw [zpow_sub₀ ht0]; ring1) | (simp [zpow_sub₀ ht0]; ring1) | (trace_state; sorry)
    rw [hfun, heq]
    simpa [rubi01_02_03_03Rule050TwoBinomialPowersRewriting] using hΦ

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.Holds .real := rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.Holds .complex := rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_real_integer_exponents : rubi01_02_03_03Rule050TwoBinomialPowersRewriting.Holds .real := rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_complex_integer_exponents : rubi01_02_03_03Rule050TwoBinomialPowersRewriting.Holds .complex := rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #26: raising the exponent of the trinomial. -/
theorem rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.body
      rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, -, -, ⟨⟨ha, hn0⟩, hp⟩, hr⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hN, ⟨-, hN2⟩, hQ⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  have hy2 : HasDerivAt (fun v => P.pow v (2 * n)) (2 * n * P.pow t (2 * n) / t) t :=
    K.hasDerivAt_pow_div hN2.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul ((hy.const_mul ((b * d + -(2 * a * e)) * c)).const_add
    (d * b ^ 2 + -(a * b * e) + -(2 * a * c * d)))).mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n + c * P.pow v (2 * n)) hQi.self_of_nhds
      (((hy.const_mul b).const_add a).add (hy2.const_mul c)))).const_mul
        (-(a * n * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul ((a * n * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hQ0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W
  rw [(double_and_negative_power_values K combine hn1).2.2.1] at hQ0 ⊢
  generalize P.pow t n = y at *
  generalize hz : a + b * y + c * y ^ 2 = z at hQ0 ⊢
  generalize hs : b ^ 2 + -(4 * a * c) = s at hr ⊢
  field_simp
  rw [← hz, ← hs]
  ring

theorem rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

/-- #27: raising the exponent of the trinomial, `b = 0`. -/
theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.conditions
      rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.body
      rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.result rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, -, -, ⟨ha, hn0⟩, hp⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨hN, hN2, hQ⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  have hy2 : HasDerivAt (fun v => P.pow v (2 * n)) (2 * n * P.pow t (2 * n) / t) t :=
    K.hasDerivAt_pow_div hN2.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul ((hy.const_mul (e)).const_add (d))).mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * P.pow v (2 * n)) hQi.self_of_nhds
      ((hy2.const_mul c).const_add a))).const_mul (-(2 * a * n * (p + 1))⁻¹)).add
    (hΦ.const_mul ((2 * a * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hQ0]
  generalize P.pow (a + c * P.pow t (2 * n)) p = W
  rw [(double_and_negative_power_values K combine hn1).2.2.1] at hQ0 ⊢
  generalize P.pow t n = y at *
  generalize hz : a + c * y ^ 2 = z at hQ0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_real : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_complex : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #41: `a + b x^(-n) + c x^(-2 n) = x^(-2 n) (c + b x^n + a x^(2 n))`. -/
theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.conditions
      rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.body
      rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q, env "n" = n, env "mn" = mn, env "mn2" = mn2 at *
  obtain ⟨rfl, rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + b * P.pow x (-n) + c * P.pow x (2 * -n) =
      P.pow x n ^ (-2 : ℤ) * (c + b * P.pow x n + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [mul_neg, h1, h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(2 * n * k) = ((0 : ℤ) : 𝕜) + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + b * P.pow x n + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule049BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

omit [CharZero 𝕜] in
/-- #42: `a + c x^(-2 n) = x^(-2 n) (c + a x^(2 n))`. -/
theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule050TwoBinomialPowersRewriting.conditions
      rubi01_02_03_03Rule050TwoBinomialPowersRewriting.body
      rubi01_02_03_03Rule050TwoBinomialPowersRewriting.result rubi01_02_03_03Rule050TwoBinomialPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule050TwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q, env
    "n" = n, env "mn2" = mn2 at *
  obtain ⟨rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hN, hD⟩, hM, hQ⟩ := hF
  have factor (x : 𝕜) (h : P.powDefined x n) : a + c * P.pow x (-(2 * n)) =
      P.pow x n ^ (-2 : ℤ) * (c + a * P.pow x (2 * n)) := by
    obtain ⟨y0, -, h2, h1, h3⟩ := double_and_negative_power_values K combine h
    simp only [h2, h3, zpow_neg, zpow_ofNat]
    field_simp
    ring
  have hexp : -(2 * n * k) = ((0 : ℤ) : 𝕜) + n * ((-2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hzero (x : 𝕜) (h : P.powDefined x n) := K.int_defined x 0 (K.ne_zero _ _ h)
  have hXk : ∀ᶠ x in 𝓝 t, P.powDefined x (-(2 * n * k)) := by
    rw [hexp]
    filter_upwards [hN] with x h using (combine x _ n _ (hzero x h) h).1
  have hN2 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) := hN.mono fun x h => (double_and_negative_power_values K combine h).2.1
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (c + a * P.pow x (2 * n)) k := by
    filter_upwards [hN, hQ] with x h₁ h₂
    exact K.int_defined _ k (right_ne_zero_of_mul (factor x h₁ ▸ K.ne_zero _ _ h₂))
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have hn := hN.self_of_nhds
  rw [hexp, (combine t _ n _ (hzero t hn) hn).2, K.pow_int, K.pow_int, K.pow_int, factor t hn,
    mul_zpow, ← zpow_mul, zpow_zero]
  ring

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule050TwoBinomialPowersRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule050TwoBinomialPowersRewriting.HoldsForAllExponents .complex :=
  rubi01_02_03_03Rule050TwoBinomialPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.x rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.conditions rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.body rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.result
      rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.integrals rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution
    (.var rfl) (by decide)))) (.var rfl) (by decide)) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.pow .of_linear_substitution (.var rfl) (by decide)))) (.app2 _ (.var rfl) (.pow .of_linear_substitution
    (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp [DefinedWithPowers]) (by
    simp [evalWithPowers, show rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.var rfl) (by decide))

theorem rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution .real :=
  rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution .complex :=
  rubi01_02_03_03Rule045PowerOfBinomialInLinearTimesPowerOfTrinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.x rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.conditions rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.body rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.result
      rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.integrals rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "u0" "u1" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow .of_linear_substitution
    (.var rfl) (by decide)))) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.pow .of_linear_substitution (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl (by simp
    [DefinedWithPowers]) (by simp [evalWithPowers, show rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution.x = "x" from rfl])) (by decide)))) (.var rfl) (by
    decide))

theorem rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution .real :=
  rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution .complex :=
  rubi01_02_03_03Rule046TwoPowersOfBinomialInLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction_holds_complex : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction, rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction_holds_real : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction, rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction, rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h3 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h5 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction_holds_complex : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction_holds_real : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction_holds_real_integer_exponents : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h1 := h (.int (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h2 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting.conditions rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting.body rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting.result rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, ⟨k1, rfl⟩, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  exact ⟨⟨⟨H10, H11⟩, ⟨H10, H13⟩, H14⟩, rfl⟩

theorem rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting_holds_real : rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting_holds_complex : rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule028BinomialPowerOverTrinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting.conditions rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting.body rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting.result rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, ⟨k1, rfl⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨⟨H8, H9⟩, H10, H11⟩, rfl⟩

theorem rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting_holds_real : rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting_holds_complex : rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule029BinomialPowerOverBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion.conditions rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion.body rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion.result rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, -, -, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H13 ⊢
  have hp2 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q
      * (d + e * P.pow x n)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨⟨H9, H10⟩, ⟨⟨H9, hp2.1⟩, H9⟩, ⟨H9, hp1.1⟩, H13⟩, ⟨H2, H2⟩, ?_⟩
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) q = X2 at *
  generalize eD1 : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X1 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion_holds_real : rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion_holds_complex : rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion.HoldsForAllExponents .complex := rubi01_02_03_03Rule030BinomialPowerOverTrinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion.conditions rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion.body rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion.result rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, -, -, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H10 ⊢
  have hp2 := L.shift (v := d + e * P.pow x n) (e := q + 1) (r := P.pow (d + e * P.pow x n) q
      * (d + e * P.pow x n)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨⟨H7, H8⟩, ⟨⟨H7, hp2.1⟩, H7⟩, hp1.1, H10⟩, ⟨H1, H1⟩, ?_⟩
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) q = X2 at *
  generalize eD1 : c * d ^ 2 + a * e ^ 2 = D1 at *
  generalize eD2 : a + c * X1 ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion_holds_real : rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion_holds_complex : rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion.HoldsForAllExponents .complex := rubi01_02_03_03Rule031BinomialPowerOverBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  exact ⟨⟨H9, ⟨H9, H11⟩, H12⟩, rfl⟩

theorem rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule036BinomialTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.conditions rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.body rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.result rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  exact ⟨⟨H7, H8, H9⟩, rfl⟩

theorem rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_real : rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule037BinomialTimesBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  exact ⟨⟨⟨H9, H10⟩, ⟨H9, H12⟩, H13⟩, rfl⟩

theorem rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule043BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule044TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule044TwoBinomialPowersRewriting.body rubi01_02_03_03Rule044TwoBinomialPowersRewriting.result rubi01_02_03_03Rule044TwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule044TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  exact ⟨⟨⟨H8, H9⟩, H10, H11⟩, rfl⟩

theorem rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule044TwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule044TwoBinomialPowersRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule044TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "b" = b,
      env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := n) (r := (P.pow x (-1 * n))⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n) (r := (P.pow x (-1 * n) ^ 2)⁻¹) (-2) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n * (k1 : 𝕜)) (r := P.pow x (-1 * n) ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H12 ⊢
  have hn1 : P.pow x (-1 * n)
      * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x (-1 * n)) (e := (k1 : 𝕜)) (r := (P.pow x (-1 * n)
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d + e * P.pow x (-1 * n) = (P.pow x (-1 * n) * e + d) by ring, ])
  have hx1 : P.pow x (-1 * n) ≠ 0 := (L.pow_ne H8)
  have hn2 : e + d * (P.pow x (-1 * n))⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x (-1 * n))⁻¹ = ((P.pow x (-1 * n) * e + d)) / (P.pow x (-1
        * n)) by (generalize P.pow x (-1 * n) = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz1 : P.pow x (-1 * n) ^ (-k1) = (P.pow x (-1
      * n) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x (-1 * n))⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x (-1
      * n) * e + d) ^ k1 * (P.pow x (-1 * n) ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x (-1 * n))⁻¹ = (P.pow x (-1 * n) * e + d) * P.pow x (-1
          * n) ^ (-1 : ℤ) by (generalize P.pow x (-1 * n) = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x (-1 * n)), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp3.1, hp1.1, hp5.1⟩, ⟨hp1.1, hp2.1⟩, H12⟩, ?_⟩
  have hx2 : P.pow x (-1 * n) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  generalize P.pow x (-1 * n) = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize P.pow (a + b * X1⁻¹ + c * (X1 ^ 2)⁻¹) p = X3 at *
  generalize (X1 * e + d) ^ k1 = X4 at *
  field_simp

theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule047BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule048TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule048TwoBinomialPowersRewriting.body rubi01_02_03_03Rule048TwoBinomialPowersRewriting.result rubi01_02_03_03Rule048TwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule048TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "mn" = mn, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := -2 * mn) (r := (P.pow x mn ^ 2)⁻¹) (-2) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := mn * (k1 : 𝕜)) (r := P.pow x mn ^ k1) k1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * mn) (r := (P.pow x mn)⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2] at H11 ⊢
  have hn1 : P.pow x mn * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x mn) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show d + e * P.pow x mn = (P.pow x mn * e + d) by ring, ])
  have hx1 : P.pow x mn ≠ 0 := (L.pow_ne H8)
  have hn2 : e + d * (P.pow x mn)⁻¹ ≠ 0 := by
    rw [show e + d * (P.pow x mn)⁻¹ = ((P.pow x mn
        * e + d)) / (P.pow x mn) by (generalize P.pow x mn = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H8))
  have hz1 : P.pow x mn ^ (-k1) = (P.pow x mn ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := e + d * (P.pow x mn)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x mn
      * e + d) ^ k1 * (P.pow x mn ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show e + d * (P.pow x mn)⁻¹ = (P.pow x mn * e + d)
          * P.pow x mn ^ (-1 : ℤ) by (generalize P.pow x mn = X1 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x mn), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨⟨hp2.1, hp3.1, hp5.1⟩, hp1.1, H11⟩, ?_⟩
  have hx2 : P.pow x mn ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H8))
  generalize P.pow x mn = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize P.pow (a + c * (X1 ^ 2)⁻¹) p = X3 at *
  generalize (X1 * e + d) ^ k1 = X4 at *
  field_simp

theorem rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule048TwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule048TwoBinomialPowersRewriting.HoldsForAllExponents .complex := rubi01_02_03_03Rule048TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.3 #68, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:68"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I1")) (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int (-1))))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.pow (.int 2) (.int (-1))))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["d", "e", "n", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.or (.gt (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (.nint (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))) (.ge (.int 0) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202764
  description := "RUBI 1.2.3.3 #68"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:68" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#68"

theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate.body rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate.result rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, -, H3, H4, H5, H6, H7, H8, Hg1⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2)
        * (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2) * (2
        * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  have hn7 : 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 = 2 * I.root (b ^ 2 + -1 * 4 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1))
  refine ⟨⟨⟨⟨(L.rootDefined_of_nonneg _ Hg1), H9⟩, hn4⟩, ⟨(L.rootDefined_of_nonneg _ Hg1), H9⟩, hn6⟩,
      ⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn7⟩, (L.rootDefined_of_nonneg _ Hg1), hn7⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow x n = X1 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X2 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X2 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X2 * 2⁻¹ + c * X1 = D1 at *
  generalize eD2 : b * 2⁻¹ + X2 * 2⁻¹ + c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X2 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate_holds_complex : rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_03_03Rule026BinomialOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.3 #70, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:70"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["d", "e", "n", "q", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "q"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202770
  description := "RUBI 1.2.3.3 #70"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:70" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#70"

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate.body rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate.result rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, H2, -, H3, H4, H5, H6, H7, H8, Hg1⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H13 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H8)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨H9, H10⟩, ⟨(L.rootDefined_of_nonneg _ Hg1), H9⟩, hn4⟩, ⟨H9, H10⟩, ⟨(L.rootDefined_of_nonneg _ Hg1),
      H9⟩, hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg1), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) q = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate_holds_real : rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate_holds_complex : rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_03_03Rule032BinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.2.3.3 #71, with -a c ≥ 0. -/
def rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:71"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q")) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["d", "e", "n", "q", "a", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .nint (.var "q"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202771
  description := "RUBI 1.2.3.3 #71"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:71" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#71"

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate.conditions rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate.body rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H1, -, H2, H3, H4, H5, H6, Hg1⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H10 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : c * (P.pow x n ^ 2 * c + a) ≠ 0 := by
    rw [show c * (P.pow x n ^ 2 * c + a) = c * (P.pow x n ^ 2 * c + a) by ring]
    exact mul_ne_zero (H6) (hn1)
  have hn3 : P.pow x n * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : I.root (-1 * a * c) 2 + -1 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : P.pow x n * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn6 : I.root (-1 * a * c) 2 + c * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6))))
  refine ⟨⟨⟨⟨H7, H8⟩, ⟨(L.rootDefined_of_nonneg _ Hg1), H7⟩, hn4⟩, ⟨H7, H8⟩, ⟨(L.rootDefined_of_nonneg _ Hg1),
      H7⟩, hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn7⟩, (L.rootDefined_of_nonneg _ Hg1), hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H6)))
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) q = X2 at *
  generalize I.root (-1 * a * c) 2 = X3 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X3 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X3 + -1 * c * X1 = D1 at *
  generalize eD2 : X3 + c * X1 = D2 at *
  generalize eD3 : X3 ^ 2 / -c + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate_holds_real : rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate_holds_complex : rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_02_03_03Rule033BinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewriting_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_03_03Rule042TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule042TwoBinomialPowersRewriting.body rubi01_02_03_03Rule042TwoBinomialPowersRewriting.excluded := by
  refine L.excluded_point_isolated fun env hc x hN => ?_
  simp only [rubi01_02_03_03Rule042TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, zpow_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5, H6⟩ := hc
  have hn1 : -e ≠ 0 := fun h => H3 (by linear_combination -h)
  have hd : ∀ᶠ y in 𝓝 x, P.powDefined y n := hN.mono fun y hy => by
    obtain ⟨⟨H, _⟩, _, _⟩ := hy
    exact H
  have hp := hd.self_of_nhds
  filter_upwards [hd.filter_mono nhdsWithin_le_nhds,
      L.eventually_ne_zero_pow (d) (b := -e) hn1 H4 hp] with y hy h
  exact ⟨hy, fun h0 => h (by linear_combination h0)⟩

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule042TwoBinomialPowersRewriting.conditions (undefinedAtZerosOf rubi01_02_03_03Rule042TwoBinomialPowersRewriting.body rubi01_02_03_03Rule042TwoBinomialPowersRewriting.excluded) rubi01_02_03_03Rule042TwoBinomialPowersRewriting.result rubi01_02_03_03Rule042TwoBinomialPowersRewriting.integrals := by
  refine L.linear_combination_holds_away_from_excluded rubi01_02_03_03Rule042TwoBinomialPowersRewriting.excluded (by decide) fun env hc x hN => ?_
  simp only [rubi01_02_03_03Rule042TwoBinomialPowersRewriting, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, ⟨k1, rfl⟩, -, H2, H3, H4, H5, H6⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨⟨⟨H7, H8⟩, H9, H10⟩, _, Hx⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H10 ⊢
  have hn1 : P.pow x n * e + d ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hn3 : -(P.pow x n * e) + d ≠ 0 := fun h => Hx (by linear_combination h)
  have hn4 : d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 ≠ 0 := by
    rw [show d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 = (-(P.pow x n * e) + d) * (P.pow x n
        * e + d) by ring]
    exact mul_ne_zero (hn3) (hn1)
  have hp2 := L.pow_eq_of_zpow_eq (v := d + e * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show d + e * P.pow x n = (P.pow x n * e + d) by ring, ])
  have hn2 : d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n * (d ^ 2 + -1
      * e ^ 2 * P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n * (d ^ 2 + -1
        * e ^ 2 * P.pow x n ^ 2)⁻¹ = (1) / ((P.pow x n
        * e + d)) by (rw [one_div]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 = D at *; field_simp; linear_combination eD)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hp3 := L.pow_eq_of_zpow_eq (v := d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n
      * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹) (e := -1 * (k1 : 𝕜)) (r := (P.pow x n
      * e + d) ^ k1) (-k1) (hn2)
      (by push_cast; ring) (by
      rw [show d * (d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2)⁻¹ + -1 * e * P.pow x n * (d ^ 2 + -1
          * e ^ 2 * P.pow x n ^ 2)⁻¹ = (P.pow x n
          * e + d) ^ (-1 : ℤ) by (rw [zpow_neg_one]; refine eq_inv_of_mul_eq_one_left ?_; generalize eD : d ^ 2 + -1 * e ^ 2 * P.pow x n ^ 2 = D at *; field_simp; linear_combination eD), ← zpow_mul (P.pow x n * e + d), show (-1 : ℤ) * (-k1) = k1 by ring])
  simp only [hp2.2, hp3.2]
  refine ⟨⟨⟨hp1.1, H10⟩, ⟨⟨hp1.1, hn4⟩, H7, hp1.1, hn4⟩, hp3.1⟩, ?_⟩
  ring

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads rubi01_02_03_03Rule042TwoBinomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads], fun E _ => ⟨rubi01_02_03_03Rule042TwoBinomialPowersRewriting_excluded_points_isolated (InterpretationLawsNearPoint.realWithHeads E),
      rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E)⟩⟩

theorem rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads rubi01_02_03_03Rule042TwoBinomialPowersRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule042TwoBinomialPowersRewriting.heads], fun E _ => ⟨rubi01_02_03_03Rule042TwoBinomialPowersRewriting_excluded_points_isolated (InterpretationLawsNearPoint.complexWithHeads E),
      rubi01_02_03_03Rule042TwoBinomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule027BinomialOverTrinomialExpansion.conditions rubi01_02_03_03Rule027BinomialOverTrinomialExpansion.body rubi01_02_03_03Rule027BinomialOverTrinomialExpansion.result rubi01_02_03_03Rule027BinomialOverTrinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule027BinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, hn, ⟨⟨hc0, h1⟩, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := L.pow_half_defined_and_pow_eq_sq H hx hn
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c * ((q + -1 * r * X + X ^ 2) * (q + r * X + X ^ 2)) := by
    linear_combination -e3 + X ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * c * q * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hq0) hr0
  have hk' : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk hk'
  generalize e1 : q + -1 * r * X + X ^ 2 = D1 at *
  generalize e2 : q + r * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_real : rubi01_02_03_03Rule027BinomialOverTrinomialExpansion.HoldsForAllExponents .real := rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_of_laws InterpretationLaws.real
    root_defined_of_pow_defined_of_not_int_real

theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_complex : rubi01_02_03_03Rule027BinomialOverTrinomialExpansion.HoldsForAllExponents .complex := rubi01_02_03_03Rule027BinomialOverTrinomialExpansion_holds_of_laws InterpretationLaws.complex
    root_defined_of_pow_defined_of_not_int_complex

end

end OSR.Rubi
