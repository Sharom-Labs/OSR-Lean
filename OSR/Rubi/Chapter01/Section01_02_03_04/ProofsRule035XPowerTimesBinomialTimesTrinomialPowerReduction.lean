module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules027To038OfXPowerTimesBinomialTimesPower
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:37"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.var "n"))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "p", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)]
  priority := 12133
  description := "RUBI 1.2.3.4 #37"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:37" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#37"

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
theorem rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.conditions rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.body rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.result rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.result) (rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hrel
  have hn2 : FieldInterpretation.real.toInt? (env "n2") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by rw [hrel,en]; exponentCast)
  have hx0 : FieldInterpretation.real.toInt? (env "m" + ((-1) * env "n")) = some (m - n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em, en]; exponentCast)
  have hx1 : FieldInterpretation.real.toInt? ((2) * env "n") = some (2*n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx2 : FieldInterpretation.real.toInt? (env "n" + -1) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx3 : FieldInterpretation.real.toInt? ((env "n" + -1) + (-1)) = some (n - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx4 : FieldInterpretation.real.toInt? ((env "m" + ((-1) * env "n")) + (1)) = some (m - n + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em, en]; exponentCast)
  have hx5 : FieldInterpretation.real.toInt? (((env "m" + ((-1) * env "n")) + (1)) + (-1)) = some (m - n) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em, en]; exponentCast)
  have hx6 : FieldInterpretation.real.toInt? (env "p" + (1)) = some (p + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx7 : FieldInterpretation.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx8 : FieldInterpretation.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx9 : FieldInterpretation.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  simp only [neg_one_mul] at hx0 hx4 hx5
  have guard0 := hcs (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at guard0
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard3 := hcs (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at guard3
  have bound3 : n < m + 1 := by exact_mod_cast guard3
  have guard4 := hcs (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at guard4
  have guard6 := hcs (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at guard6
  have hdom := hF.self_of_nhds
  trinomialSimp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul] at hdom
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
  · trinomialSimp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, IsDifferentiable, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, IsDifferentiable, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, derivativeExpr, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, hx7, hx8, hx9, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [zpow_two_mul_sub_one_eq_mul]
    have hshift : (env "f"*t)^m = (env "f"*t)^(m-n) * (env "f"*t)^n := by
      conv_lhs => rw [show m = (m-n)+n by omega]
      exact zpow_add' (Or.inr (Or.inl (by omega)))
    rw [hshift, mul_zpow (env "f") t n, Toolkit.real_zpow_succ_of _ (m-n) (Or.inr (by omega))]
    have hn0 : n ≠ 0 := by omega
    rw [← Toolkit.real_zpow_add_neg_one_mul (env "f") n hn0 (by intro h; omega)]
    generalize (env "f"*t)^(m-n) = M
    generalize (env "a" + env "b"*t^n + env "c"*(t^n)^2)^p = P
    have hnonzero : n ≠ 0 := by nonzeroExponent
    rw [← Toolkit.real_zpow_add_neg_one_mul _ n hnonzero htime]
    have hDen : env "m" + env "n"*(2*env "p"+1)+1 ≠ 0 := by assumption
    field_simp
    ring_nf at hDen ⊢
    field_simp (disch := first | assumption | (intro h; apply hDen; linear_combination h))
    ring1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #37: lowering the exponent of `f x` by `n`. -/
theorem rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.conditions
      rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.body
      rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.result rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, -, hn, -, -, -, -, hc, hs⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN⟩, ⟨-, hN2⟩, hQ⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hXr := hX.mono fun x hx => K.defined_add_int (-N + 1) hx
  have hXi := hX.mono fun x hx => K.defined_add_int (-N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (1) hx
  have hfM := K.int_defined f (N + -1) hf
  have hfp : P.pow f ((N : 𝕜) + -1) = f ^ N * f⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hf]; exact_mod_cast K.pow_int f (N + -1)
  push_cast at hXr hXi hQi hfM
  simp only [← add_assoc] at hXr
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp_all, ?_⟩⟩
  simp only [hfp]
  have h := (((K.hasDerivAt_const_mul_pow_div hXr.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ N + c * v ^ (2 * N)) hQi.self_of_nhds
      (Toolkit.hasDerivAt_zpow_trinomial a b c N ht))).const_mul (e * (f ^ N * f⁻¹) *
      (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)).add
    (hΦ.const_mul (-(f ^ N * (c * (m + (N : 𝕜) * (2 * p + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-N + 1) hX0 (show m + -(N : 𝕜) + 1 = m + ((-N + 1 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-N) hX0 (show m + -(N : 𝕜) = m + ((-N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_add₀ hX0, zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_real : rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_complex : rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy_holds_complex : rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy, rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h6 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h9 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy_holds_real : rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy, rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h6 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h9 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy_holds_real_integer_exponents : rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy, rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h4 := h (.gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h5 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h6 := h (.int (.var "p")) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h7 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h8 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      have h9 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_04Rule035XPowerTimesBinomialTimesTrinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents
