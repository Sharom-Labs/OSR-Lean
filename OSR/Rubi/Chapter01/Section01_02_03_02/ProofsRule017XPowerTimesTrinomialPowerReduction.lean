module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.TrinomialSupport
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.var "b") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.var "p") (.int 1)))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int 2) (.var "n")) (.app2 .add (.var "p") (.int 1)))) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 3)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .int (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 12188
  description := "RUBI 1.2.3.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:13" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#13"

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
theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.conditions rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.body rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfInTrinomialSupport rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.result) (rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOneInTrinomialSupport rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have hrel := hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate])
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
  have hx4 : FieldInterpretation.real.toInt? (env "n" + (-1)) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have hx5 : FieldInterpretation.real.toInt? ((env "p" + (1)) + (-1)) = some (p) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; exponentCast)
  have hx6 : FieldInterpretation.real.toInt? (((2) * env "n") + (-1)) = some (2*n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; exponentCast)
  have guard2 := hcs (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, en] at guard2
  have bound2 : (0) < n := by exact_mod_cast guard2
  have guard4 := hcs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep] at guard4
  have bound4 : p < (-1) := by exact_mod_cast guard4
  have guard5 := hcs (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at guard5
  have hdom := hF.self_of_nhds
  trinomialSimp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, Defined, eval, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul] at hdom
  have htime : (n < 0 → t ≠ 0) := by clear * - hdom; tauto
  have htimeOk : t ≠ 0 ∨ 0 ≤ n := by by_cases h : n < 0; exact Or.inl (htime h); exact Or.inr (by omega)
  have hpoly : p < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := by clear * - hdom; tauto
  have hpolyOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p := by by_cases h : p < 0; exact Or.inl (hpoly h); exact Or.inr (by omega)
  have hscale : m < 0 → env "d" ≠ 0 ∧ t ≠ 0 := by clear * - hdom; tauto
  have hscaleOk : env "d"*t ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (mul_ne_zero (hscale h).1 (hscale h).2)
    · exact Or.inr (by omega)
  have htDouble : 2*n < 0 → t ≠ 0 := fun _ => htime (by omega)
  have hnextQ : p+1 < 0 → (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 := fun _ => hpoly (by omega)
  have hnextQOk : (env "a" + env "b"*t^n + env "c"*(t^n)^2) ≠ 0 ∨ 0 ≤ p+1 := hpolyOk.imp_right (by omega)
  have htDoubleOk : t ≠ 0 ∨ 0 ≤ 2*n := htimeOk.imp_right (by omega)
  have hscaleSplit : (env "d" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m := hscaleOk.imp_left mul_ne_zero_iff.mp
  have hnextX : m+1 < 0 → env "d" ≠ 0 ∧ t ≠ 0 := fun _ => hscale (by omega)
  have hnextXOk : (env "d" ≠ 0 ∧ t ≠ 0) ∨ 0 ≤ m+1 := hscaleSplit.imp_right (by omega)
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trinomialSimp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, IsDifferentiable, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, IsDifferentiable, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, Defined, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, Expr.varList, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    all_goals repeat' apply And.intro
    all_goals domainConjunct
  · trinomialSimp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, leftSummandOrSelfInTrinomialSupport, leftFactorOfRightSummandOrOneInTrinomialSupport, eval, derivativeExpr, hm, hn, hp, hn2, hx0, hx1, hx2, hx3, hx4, hx5, hx6, Toolkit.real_zpow_two_mul]
    rw [Toolkit.real_zpow_succ_of _ m hscaleOk]
    rw [Toolkit.real_zpow_succ_of _ p hpolyOk]
    rw [zpow_two_mul_sub_one_eq_mul]
    generalize (env "d"*t)^m = M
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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction
  _root_.OSR.Rubi.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule020XPowerOverTrinomialReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.2 #13: raising the exponent of the trinomial. -/
theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.body
      rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, -, -, -, -, hk, hD⟩ := hcs
  obtain ⟨⟨⟨ha, hdd⟩, hn⟩, hp⟩ := id hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX, ⟨hN, hN2⟩, hTi⟩, hN⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hN⟩, ⟨hN, hN2⟩, hTi⟩,
    Or.inl ⟨hk, hD⟩⟩, Or.inl ⟨⟨⟨ha, hn⟩, hp⟩, hD⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul (((K.hasDerivAt_pow_div hN0).const_mul
    _).const_add _)).mul (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
      hTi.self_of_nhds)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : b ^ 2 + -(4 * a * c) = s at *
  field_simp
  subst hz hr
  ring

theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction_holds_complex : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h4 := h (.int (.var "p")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h5 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction_holds_real : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h4 := h (.int (.var "p")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h5 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction, rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h4 := h (.int (.var "p")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h5 := h (.gt (.int (-1)) (.var "p")) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h6 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h7 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h8 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      have h9 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate_holds_real_integer_exponents
