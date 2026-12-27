module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01.Lemmas
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.CubeRootCubic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

/-- RUBI 1.1.3.1 #3 when a ≠ 0 -/
def rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:3"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "a") (.int (-1))))
  independent := ["a", "b", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "p")) (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)]
  priority := 7060
  description := "RUBI 1.1.3.1 #3 when a ≠ 0"
  provenance := Section01_01.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:3" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#3"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.3.1 #3** with `a ≠ 0`. -/
theorem rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.conditions rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.body
      rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have heq := hc (.eq (.app2 .add (.app2 .add (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
    (.var "p")) (.int 1)) (.int 0)) (by simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_neg_one] at heq
  rcases hkn : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hn : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hj0 : (j : 𝕜) ≠ 0 := hn ▸ heq.1
  have hqj : ((q : 𝕜) + 1) * j = -1 := by
    have h2 := heq.2
    rw [hn, hp] at h2
    field_simp at h2
    linear_combination h2
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.body →
      (j < 0 → w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w ^ j ≠ 0) := by
    intro w h
    simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate, Defined, eval, hkn, hkp] at h
    tauto
  have hDG : ∀ w, (j < 0 → w ≠ 0) → (q < 0 → env "a" + env "b" * w ^ j ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate, Defined, eval, hkn, hkp1, Toolkit.toInt_neg_one, ha]
    exact ⟨fun h => h1 h, fun h => h2 (by omega)⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.result =
        w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ := by
      intro w
      simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate, eval, hkn, hkp1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.body =
        (env "a" + env "b" * t ^ j) ^ q := by
      simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate, eval, hkn, hkp]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.result) =
        fun w => w * (env "a" + env "b" * w ^ j) ^ (q + 1) * (env "a")⁻¹ from funext hE]
    have hj : j ≠ 0 := fun h => hj0 (by rw [h]; simp)
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hx1 : t ≠ 0 ∨ 0 ≤ j - 1 := by
      by_cases h : j < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hu : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hu0 : env "a" + env "b" * t ^ j ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have htj : t ^ j = t ^ (j - 1) * t := by
      rw [← Toolkit.zpow_add_one_of _ _ hx1, sub_add_cancel]
    have hin : HasDerivAt (fun w => env "a" + env "b" * w ^ j)
        (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    refine (((hasDerivAt_id' t).mul (HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hu)
      hin)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    rw [Toolkit.zpow_add_one_of _ _ hu0]
    generalize (env "a" + env "b" * t ^ j) ^ q = V
    rw [htj]
    generalize t ^ (j - 1) = T
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ ha]
    linear_combination (V * env "b" * T * t) * hqj

theorem rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.Holds .real :=
  rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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

omit [CharZero 𝕜] in
/-- 1.1.3.1 #6: rewriting as the same integral. -/
theorem rubi01_01_03_01Rule002BinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule002BinomialPowerUnevaluated.conditions
      rubi01_01_03_01Rule002BinomialPowerUnevaluated.body rubi01_01_03_01Rule002BinomialPowerUnevaluated.result
      rubi01_01_03_01Rule002BinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule002BinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_01Rule002BinomialPowerUnevaluated_holds_real : rubi01_01_03_01Rule002BinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule002BinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_01Rule002BinomialPowerUnevaluated_holds_complex : rubi01_01_03_01Rule002BinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule002BinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_03_01Rule001BinomialPowerClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.1 #3: the integral of `(a + b x^n)^p` has one term when `1 / n + p + 1 = 0`. -/
theorem rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.conditions
      rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.body
      rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, h1⟩, ha⟩ := hcs
  obtain ⟨hN, hA⟩ := hF
  have hn0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hN, hAi⟩, Or.inl ha⟩, ?_⟩
  refine (((hasDerivAt_id' t).mul (K.hasDerivAt_binomial_pow_div hN0 hAi.self_of_nhds)).mul_const
    _).congr_deriv ?_
  rw [K.pow_add_one p hA0]
  have h2 : 1 + (p + 1) * n = 0 := by
    have : n * n⁻¹ = 1 := mul_inv_cancel₀ hn0
    linear_combination n * h1 - this
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow t n = X at *
  have key : a + b * X + (p + 1) * b * n * X = a := by linear_combination b * X * h2
  trans U * (a + b * X + (p + 1) * b * n * X) / a
  · generalize a + b * X = z at hA0 ⊢
    field_simp
    try ring
  · rw [key]
    field_simp

theorem rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_real : rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_01Rule001BinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_01_03_01Rule001BinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_01Rule001BinomialPowerClosedForm, rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_01Rule001BinomialPowerClosedForm_holds_complex : rubi01_01_03_01Rule001BinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_01Rule001BinomialPowerClosedForm, rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_03_01Rule001BinomialPowerClosedForm_holds_real : rubi01_01_03_01Rule001BinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_01Rule001BinomialPowerClosedForm, rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_03_01Rule001BinomialPowerClosedForm_holds_real_integer_exponents : rubi01_01_03_01Rule001BinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_03_01Rule001BinomialPowerClosedForm, rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_03_01Rule001BinomialPowerClosedFormNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.1.3.1 #12, with a > 0, b > 0. -/
def rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 3) (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.int 3) (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "a") (.pow (.int 3) (.int (-1))))) (.pow (.var "b") (.pow (.int 3) (.int (-1))))) (.var "x"))) (.app2 .mul (.pow (.pow (.var "b") (.pow (.int 3) (.int (-1)))) (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.var "a") (.int 0),
    .gt (.var "b") (.int 0)]
  priority := 200974
  description := "RUBI 1.1.3.1 #12"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:12" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#12"

theorem rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate.conditions rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate.body rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate.result rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, Hg1, Hg2⟩ := hc
  have hn1 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
        * x ^ 2) * h + -x ^ 3
        * L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg2) 3 (by norm_num) + -1 * L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg1) 3 (by norm_num))
  have hn2 : P.pow a 3⁻¹ + P.pow b 3⁻¹ * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : P.pow a 3⁻¹ ^ 2 - P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hF (by
    linear_combination (P.pow a 3⁻¹ + P.pow b 3⁻¹ * x) * h + -x ^ 3
        * L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg2) 3 (by norm_num) + -1 * L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg1) 3 (by norm_num))
  have hn4 : P.pow a 3⁻¹ ^ 2 + -1 * P.pow a 3⁻¹ * P.pow b 3⁻¹ * x + P.pow b 3⁻¹ ^ 2
      * x ^ 2 ≠ 0 := fun h => hn3 (by linear_combination h)
  refine ⟨⟨⟨⟨Or.inr (L.powDefined_of_pos Hg1), Or.inr (L.powDefined_of_pos Hg2)⟩, hn2⟩,
      ⟨Or.inr (L.powDefined_of_pos Hg1), Or.inr (L.powDefined_of_pos Hg2)⟩, ⟨⟨Or.inr (L.powDefined_of_pos Hg1),
      Or.inr (L.powDefined_of_pos Hg1), Or.inr (L.powDefined_of_pos Hg2)⟩, Or.inr (L.powDefined_of_pos Hg2)⟩, hn4⟩,
      ⟨⟨Or.inr (L.powDefined_of_pos Hg1),
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne (L.powDefined_of_pos Hg1))))⟩,
      Or.inr (L.powDefined_of_pos Hg1),
      mul_ne_zero (by norm_num) (pow_ne_zero _ ((L.pow_ne (L.powDefined_of_pos Hg1))))⟩, ?_⟩
  have hx1 : P.pow b 3⁻¹ ≠ 0 := (L.pow_ne (L.powDefined_of_pos Hg2))
  have hx2 : P.pow a 3⁻¹ ≠ 0 := (L.pow_ne (L.powDefined_of_pos Hg1))
  have hs1 := L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg1) 3 (by norm_num)
  have hs2 := L.root_power_pow_eq_self (p := 3⁻¹) (L.powDefined_of_pos Hg2) 3 (by norm_num)
  generalize P.pow a 3⁻¹ = X1 at *
  generalize P.pow b 3⁻¹ = X2 at *
  obtain rfl : a = X1 ^ 3 := by linear_combination -hs1
  obtain rfl : b = X2 ^ 3 := by linear_combination -hs2
  generalize eD1 : X1 + X2 * x = D1 at *
  generalize eD2 : X1 ^ 2 + -1 * X1 * X2 * x + X2 ^ 2 * x ^ 2 = D2 at *
  generalize eD3 : (X1 ^ 3) + (X2 ^ 3) * x ^ 3 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate_holds_real : rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_01Rule005OneOverCubicBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.1.3.1 #24, with b a^(-1) > 0. -/
def rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 8)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b"]
  conditions := [.ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .gt (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 0)]
  priority := 200991
  description := "RUBI 1.1.3.1 #24"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:24" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m#24"

theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate.conditions rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate.body rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate.result rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, Hg1⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  refine ⟨⟨⟨⟨H1, Or.inr (L.powDefined_of_pos Hg1)⟩, H4, H5⟩, ⟨H1, Or.inr (L.powDefined_of_pos Hg1)⟩, H4, H5⟩, ?_⟩
  ring

theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate_holds_real : rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate_holds_complex : rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_03_01Rule029OneOverSqrtBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Normalize the cubic substitution using `B / (B²)^(1/3)` for the nonzero
coefficient `B`, so no power is taken of a negative base. The logarithms
are continued with absolute values. -/
def rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm with
  id := "integration.rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.pow (.app2 .mul (.var "b") (.pow (.pow (.pow (.var "b") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int (-1))) (.app2 .add (.app2 .mul (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))) (.app1 .arctan (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.int 2) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.pow (.var "b") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))))) (.app2 .add (.app2 .mul (.pow (.int 6) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.pow (.var "b") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 3))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.pow (.pow (.var "b") (.int 2)) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "x")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 3)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))))))))))))
  description := "Normalized cubic-binomial antiderivative with real logarithms of absolute values" }

def rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = 1`, at `x = 0`. -/
theorem rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.body rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedFormAbsoluteValueForm, rubi01_01_03_01Rule031OneOverCubeRootOfCubicBinomialClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, p3, ar, ad, realWithHeads_lt, lr, ld, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨a0, KBase0⟩ := hc
  let B := b
  have B0 : B ≠ 0 := KBase0
  have B2 : 0 < B ^ 2 := sq_pos_of_ne_zero B0
  obtain ⟨A3, _, _, A0, _⟩ := rpow_thirds B2
  let A := (B ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have k0' : B * A⁻¹ ≠ 0 := mul_ne_zero B0 (inv_ne_zero A0.ne')
  have hA : A ^ 3 = B ^ 2 := A3
  have k3' : (B * A⁻¹) ^ 3 = B := by
    rw [mul_pow, inv_pow, hA]
    field_simp [B0]
  generalize (B * ((B ^ 2) ^ (1 * 3⁻¹ : ℝ))⁻¹) = k at *
  have k0 : k ≠ 0 := k0'
  have k3 : k ^ 3 = B := k3'
  let W (v : ℝ) := (a + b * v ^ 3) ^ (1 * 3⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 3 := hF.mono fun _ h => by tauto
  have factor (v : ℝ) (hw : W v ^ 3 = a + b * v ^ 3) : W v ^ 3 - k ^ 3 * v ^ 3 = a := by rw [hw, k3]; dsimp only [B]; ring
  have htQ := hF'.self_of_nhds
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 3) :=
    let H := hasDerivAt_cubic_cube_root hQ
    cubic_binomial_substitution_slopes (W := W) (x := v) H.2.1 H.2.2
      (by change W v ^ 2 * (b * v ^ 2 / W v ^ 2) = _; field_simp [show W v ≠ 0 from H.1.ne'])
      H.1.ne' (by rw [factor v H.2.1]; exact a0)
  have H := hasDerivAt_cubic_cube_root htQ
  have hS := slopes t htQ
  refine ⟨_, _, hS.2.2.1.const_mul (k)⁻¹, ?_, ?_⟩
  · change 1 * (W t)⁻¹ =
      (k)⁻¹ * (k * a / (W t * (W t ^ 3 - k ^ 3 * t ^ 3)))
    rw [one_mul]
    have w0 : W t ≠ 0 := H.1.ne'
    rw [factor t H.2.1]
    field_simp [a0, w0, k0]
  · filter_upwards [hF'] with v hQ
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have S := slopes v hQ
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (first | simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.1 |
                 simpa only [neg_one_mul, neg_mul, one_mul, ← sub_eq_add_neg, W] using S.2.1)
    · simp only [sub_eq_add_neg, neg_one_mul, neg_mul, one_mul, W]

end OSR.Rubi
