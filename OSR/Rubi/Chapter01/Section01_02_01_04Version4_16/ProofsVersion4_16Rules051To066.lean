module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02.Lemmas
import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules001To020OfTwoPowersOfLinearAndQuadraticPower
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.QuadraticPowers
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.4List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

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
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero
attribute [local simp] _root_.OSR.Toolkit.intValue_real_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_three
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four
attribute [local simp] _root_.OSR.Toolkit.intValue_real_five
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two_add_neg_one _root_.OSR.Toolkit.intValue_real_four_add_neg_one

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- RUBI 1.2.1.4 #65 when c e (m + 2 p + 3) ≠ 0 -/
def rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:65"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0)]
  priority := 7180
  description := "RUBI 1.2.1.4 #65 when c e (m + 2 p + 3) ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:65" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#65"

/-- RUBI 1.2.1.4 #66 when c e (m + 2 p + 3) ≠ 0 -/
def rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:66"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int (-1))))
  independent := ["a", "c", "d", "e", "m", "p"]
  conditions := [.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0),
    .eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0)]
  priority := 7190
  description := "RUBI 1.2.1.4 #66 when c e (m + 2 p + 3) ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:66" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p.m#66"

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.2.1.4 #65** with `c e (m + 2 p + 3) ≠ 0`. -/
theorem rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.body rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : env "c" * env "e" * (env "m" + 2 * env "p" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate])
  have h2 := hc (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate])
  replace h1 : env "b" * env "e" * (env "m" + env "p" + 2) + 2 * env "c" * env "d" * (env "p" + 1) = 0 := by simpa [Condition.Holds, Defined, eval] using h1
  replace h2 : env "b" * env "d" * (env "p" + 1) + env "a" * env "e" * (env "m" + 1) = 0 := by simpa [Condition.Holds, Defined, eval] using h2
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.body →
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → env "d" + env "e" * w ≠ 0) → (q < 0 → env "a" + env "b" * w + env "c" * w ^ 2 ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate, Defined, eval, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, hW'.1, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.result =
        (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) *
          (env "c" * env "e" * (env "m" + 2 * env "p" + 3))⁻¹ := by
      intro w
      simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate, eval, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.body =
        t ^ 2 * (env "d" + env "e" * t) ^ k * (env "a" + env "b" * t + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "b" * w + env "c" * w ^ 2) ^ (q + 1) *
          (env "c" * env "e" * (env "m" + 2 * env "p" + 3))⁻¹ from funext hE]
    have hA : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hA0 : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "b" * t + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "b" * w + env "c" * w ^ 2)
        (env "b" * 1 + env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")).add
        (((hasDerivAt_id' t).pow 2).const_mul (env "c"))
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "d" + env "e" * t) ^ k = X
    generalize (env "a" + env "b" * t + env "c" * t ^ 2) ^ q = Y
    simp only [hm, hp] at h1 h2 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (X * Y) * (t * h1 + h2)

theorem rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **1.2.1.4 #66** with `c e (m + 2 p + 3) ≠ 0`. -/
theorem rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hW : env "c" * env "e" * (env "m" + 2 * env "p" + 3) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have h1 := hc (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate])
  have h2 := hc (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate])
  replace h1 : env "d" * (env "p" + 1) = 0 := by simpa [Condition.Holds, Defined, eval] using h1
  replace h2 : env "a" * (env "m" + 1) = 0 := by simpa [Condition.Holds, Defined, eval] using h2
  rcases hkm : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm] at h
  rcases hkp : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkp] at h
  have hm : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hp : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hkm1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hkp1 : I.toInt? (env "p" + 1) = some (q + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.body →
      (k < 0 → env "d" + env "e" * w ≠ 0) ∧ (q < 0 → env "a" + env "c" * w ^ 2 ≠ 0) := by
    intro w h
    simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm, hkp, Toolkit.toInt_two] at h
    tauto
  have hDG : ∀ w, (k < 0 → env "d" + env "e" * w ≠ 0) → (q < 0 → env "a" + env "c" * w ^ 2 ≠ 0) →
      Defined I (Function.update env "x" w) rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
    intro w h1 h2
    have hW' := hW
    simp only [mul_ne_zero_iff] at hW'
    simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, Defined, eval, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    exact ⟨⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩, hW'.1, hW'.2⟩
  have ht := hD t hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact hDG w (hD w hw).1 (hD w hw).2
  · have hE : ∀ w, eval I (Function.update env "x" w) rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result =
        (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "c" * w ^ 2) ^ (q + 1) *
          (env "c" * env "e" * (env "m" + 2 * env "p" + 3))⁻¹ := by
      intro w
      simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, eval, hkm1, hkp1, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.body =
        t ^ 2 * (env "d" + env "e" * t) ^ k * (env "a" + env "c" * t ^ 2) ^ q := by
      simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, eval, hkm, hkp, Toolkit.toInt_two]
    rw [hEF, show (fun w => eval I (Function.update env "x" w) rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (k + 1) * (env "a" + env "c" * w ^ 2) ^ (q + 1) *
          (env "c" * env "e" * (env "m" + 2 * env "p" + 3))⁻¹ from funext hE]
    have hA : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht.1 (by omega))
      · exact Or.inr (by omega)
    have hA0 : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (ht.1 h)
      · exact Or.inr (by omega)
    have hB : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q + 1 := by
      by_cases h : q + 1 < 0
      · exact Or.inl (ht.2 (by omega))
      · exact Or.inr (by omega)
    have hB0 : (env "a" + env "c" * t ^ 2) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hQ : HasDerivAt (fun w => env "a" + env "c" * w ^ 2) (env "c" * (↑2 * t ^ (2 - 1) * 1)) t :=
      (((hasDerivAt_id' t).pow 2).const_mul (env "c")).const_add (env "a")
    refine (((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hA)
      (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d"))).mul (HasDerivAt.comp t
        (hasDerivAt_zpow (q + 1) _ hB) hQ)).mul_const _).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [Toolkit.zpow_add_one_of _ _ hA0, Toolkit.zpow_add_one_of _ _ hB0]
    generalize (env "d" + env "e" * t) ^ k = X
    generalize (env "a" + env "c" * t ^ 2) ^ q = Y
    simp only [hm, hp] at h1 h2 hW ⊢
    push_cast
    rw [mul_inv_eq_iff_eq_mul₀ hW]
    linear_combination (X * Y) * (env "e" * h2 + 2 * env "c" * t * h1)

theorem rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .real :=
  rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp]
   _root_.OSR.Rubi.rubi01_02_01_04Version4_16Rule001XPowerTimesLinearPowerTimesQuadraticClosedForm _root_.OSR.Rubi.rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm
  _root_.OSR.Rubi.rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm _root_.OSR.Rubi.rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.4 #65: the integral of `x^2 (d + e x)^m (a + b x + c x^2)^p` has one term. -/
theorem rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.body
      rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hs0⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hs0⟩⟩, ?_⟩
  refine (((K.hasDerivAt_affine_pow_div hLi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_quadratic K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : (m + 1) * e * (a + b * t + c * t ^ 2) + (p + 1) * (b + c * (2 * t)) * (d + e * t) =
      c * e * (m + 2 * p + 3) * t ^ 2 := by
    linear_combination h2 + t * h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + b * t + c * t ^ 2) p = U
  trans X * U * ((m + 1) * e * (a + b * t + c * t ^ 2) + (p + 1) * (b + c * (2 * t)) * (d + e * t))
    /
      (c * e * (m + 2 * p + 3))
  · generalize a + b * t + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp

theorem rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts

omit [CharZero 𝕜] in
/-- 1.2.1.4 #66: the same for `a + c x^2`. -/
theorem rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.body
      rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h1, h2, -, ⟨hc, he⟩, hs0⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x h => K.defined_add_one h
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hLi, hAi⟩, Or.inl ⟨⟨hc, he⟩, hs0⟩⟩, ?_⟩
  refine (((K.hasDerivAt_affine_pow_div hLi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul_const _).congr_deriv ?_
  rw [K.pow_add_one m hL0, K.pow_add_one p hA0]
  have key : (m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t) =
      c * e * (m + 2 * p + 3) * t ^ 2 := by
    linear_combination e * mul_eq_zero.2 h2 + 2 * c * t * mul_eq_zero.2 h1
  generalize P.pow (d + e * t) m = X
  generalize P.pow (a + c * t ^ 2) p = U
  trans X * U * ((m + 1) * e * (a + c * t ^ 2) + (p + 1) * (c * (2 * t)) * (d + e * t)) /
      (c * e * (m + 2 * p + 3))
  · generalize a + c * t ^ 2 = z at hA0 ⊢
    generalize d + e * t = w at hL0 ⊢
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp
  · rw [key]
    generalize m + 2 * p + 3 = s at hs0 ⊢
    field_simp

theorem rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem Section01_02_01_04Version4_16.real_mul_pow {u v m : ℝ} (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, m = k)
    (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (0 < u * v ∨ u * v ≠ 0 ∧ ∃ k : ℤ, m = k) ∧
    PowerExtension.real.pow (u * v) m = PowerExtension.real.pow u m * PowerExtension.real.pow v m := by
  change _ ∧ (u * v) ^ m = u ^ m * v ^ m
  have hz : ∀ k : ℤ, m = k → (u * v) ^ m = u ^ m * v ^ m := by
    rintro k rfl
    simp only [Real.rpow_intCast, mul_zpow]
  rcases hu with hu | ⟨hu, k, hk⟩
  · rcases hv with hv | ⟨hv, k, hk⟩
    · exact ⟨Or.inl (mul_pos hu hv), Real.mul_rpow hu.le hv.le⟩
    · exact ⟨Or.inr ⟨mul_ne_zero hu.ne' hv, k, hk⟩, hz k hk⟩
  · exact ⟨Or.inr ⟨mul_ne_zero hu (hv.elim (fun h => h.ne') fun h => h.1), k, hk⟩, hz k hk⟩

/-- 1.2.1.4 #51: the two linear factors multiply to `d f + e g x²`. -/
theorem rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.conditions
    rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.result
      rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  simp only [Toolkit.real_pow_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hE, -, -⟩ := hcs
  obtain rfl : m = n := by linarith
  have he : ∀ x : ℝ, d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by
    intro x
    linear_combination -x * hE
  refine ⟨⟨?_, h3⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h1, h2] with x h h'
    rw [he]
    exact (Section01_02_01_04Version4_16.real_mul_pow h h').1
  rw [he, (Section01_02_01_04Version4_16.real_mul_pow h1.self_of_nhds h2.self_of_nhds).2]

/-- 1.2.1.4 #52: the two linear factors multiply to `d f + e g x²`. -/
theorem rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions
    rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result
      rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  simp only [Toolkit.real_pow_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hE, -, -⟩ := hcs
  obtain rfl : m = n := by linarith
  have he : ∀ x : ℝ, d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by
    intro x
    linear_combination -x * hE
  refine ⟨⟨?_, h3⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h1, h2] with x h h'
    rw [he]
    exact (Section01_02_01_04Version4_16.real_mul_pow h h').1
  rw [he, (Section01_02_01_04Version4_16.real_mul_pow h1.self_of_nhds h2.self_of_nhds).2]

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm_holds_complex_integer_exponents : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm_holds_complex : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm_holds_real : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm_holds_real_integer_exponents : rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm, rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "p") (.int 1))) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.app2 .add (.var "m") (.int 1)))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_04Version4_16Rule065XSquaredTimesLinearPowerTimesQuadraticPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm_holds_real_integer_exponents : rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "e")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.int 0))]
    (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .mul (.var "d") (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .mul (.var "a") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h6 := h (.ne (.var "p") (.int 0)) (by simp [rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_04Version4_16Rule066XSquaredTimesLinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem complex_combine_affine_powers {d e f g m : ℂ}
    (hrel : e * f + d * g = 0)
    (hd : (∃ j, FieldInterpretation.complex.toInt? m = some j) ∨ FieldInterpretation.complex.lt 0 d)
    (hf : (∃ j, FieldInterpretation.complex.toInt? m = some j) ∨ FieldInterpretation.complex.lt 0 f)
    (z : ℂ) (h₁ : PowerExtension.complex.powDefined (d + e * z) m)
    (h₂ : PowerExtension.complex.powDefined (f + g * z) m) :
    PowerExtension.complex.powDefined (d * f + e * g * z ^ 2) m ∧
      PowerExtension.complex.pow (d * f + e * g * z ^ 2) m =
        PowerExtension.complex.pow (d + e * z) m * PowerExtension.complex.pow (f + g * z) m := by
  rw [show d * f + e * g * z ^ 2 = (d + e * z) * (f + g * z) by linear_combination -z * hrel]
  by_cases hi : ∃ j : ℤ, m = j
  · obtain ⟨j, rfl⟩ := hi
    have K := PowerDerivativeLaws.complex
    exact ⟨K.int_defined _ j (mul_ne_zero (K.ne_zero _ _ h₁) (K.ne_zero _ _ h₂)),
      by rw [K.pow_int _ j, K.pow_int _ j, K.pow_int _ j, mul_zpow]⟩
  · have hi' : ¬∃ j, FieldInterpretation.complex.toInt? m = some j :=
      fun ⟨j, hj⟩ => hi ⟨j, (FieldInterpretation.complex.toInt?_eq _ _).1 hj⟩
    exact Section01_02.complex_pow_mul_of_opposite_slopes d e f g m z
      (hd.resolve_left hi') (hf.resolve_left hi') hrel hi h₁ h₂

/-- Instance: `a=c=d=e=f=1`, `g=-1`, `m=n=p=1/2`, and `x=0`; use `b=1` in the trinomial. -/
theorem rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  have K := PowerDerivativeLaws.complex
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x"
    rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.conditions
    rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.result
      rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hrel, hd, hf⟩ := hcs
  obtain rfl : m = n := by linear_combination hmn
  have step := complex_combine_affine_powers hrel hd hf
  refine ⟨⟨?_, h3⟩, fun Φ h => ?_⟩
  · filter_upwards [h1, h2] with z hu hv using (step z hu hv).1
  rwa [(step t h1.self_of_nhds h2.self_of_nhds).2] at h

/-- Instance: `a=c=d=e=f=1`, `g=-1`, `m=n=p=1/2`, and `x=0`; use `b=1` in the trinomial. -/
theorem rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  have K := PowerDerivativeLaws.complex
  change ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x"
    rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions
    rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result
      rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hrel, hd, hf⟩ := hcs
  obtain rfl : m = n := by linear_combination hmn
  have step := complex_combine_affine_powers hrel hd hf
  refine ⟨⟨?_, h3⟩, fun Φ h => ?_⟩
  · filter_upwards [h1, h2] with z hu hv using (step z hu hv).1
  rwa [(step t h1.self_of_nhds h2.self_of_nhds).2] at h

end OSR.Rubi
