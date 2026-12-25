module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter04.Section04_01_12.Lemmas
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules003To094
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:31"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.int 0)]
  priority := 19614
  description := "RUBI 4.1.12 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:31" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#31"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.body rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.result rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.integrals rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.body (rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate])
  have g1 := hc _ (show rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, im, i2] at g0 g1
  have hf := hF.self_of_nhds
  rnorm [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, Defined, eval] at hf
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := hf
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have eh : env "n"*2⁻¹ = ((m+1:ℤ):𝕜) := by push_cast; linear_combination -g0 + em
  have ih := (I.toInt?_eq _ _).2 eh
  have twice : n=(m+1)*2 := by exact_mod_cast (show (n:𝕜)=((m+1:ℤ):𝕜)*2 by rw [←en,←eh]; ring)
  have hmt : m+1 < 0 → t≠0 := fun h => dm (by omega)
  have near : m+1<0 → ∀ᶠ w in 𝓝 t, w≠0 := fun h => continuousAt_id.eventually_ne (hmt h)
  have pow2 : t^n=(t^(m+1))^2 := by rw [twice,zpow_mul]; norm_num
  have hd := hasDerivAt_zpow (m+1) t (or_iff_not_imp_left.2 (fun hh => by by_contra! h; exact hh (hmt h)))
  rnorm [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, im, i2, hm, hn, ih]
  simp only [one_div, ih, Option.some.injEq, exists_eq_left']
  refine ⟨g1, ?_, _, hd, ?_⟩
  · by_cases h : m+1<0
    · exact (near h).mono fun _ hw _ => hw
    · exact Filter.Eventually.of_forall fun _ q => (h q).elim
  rw [pow2]
  push_cast
  simp only [add_sub_cancel_right]
  have factor : (2:𝕜)*(env "n")⁻¹*((m:𝕜)+1) = 1 := by field_simp [g1]; push_cast at eh; linear_combination -2*eh
  linear_combination - (t^m * I.sin (env "a"+env "b"*(t^(m+1))^2)) * (factor)

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.Holds .real := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.Holds .complex := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:32"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))))]
  substs := [("I1", (.pow (.var "x") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))]
  independent := ["a", "b", "m", "n"]
  conditions := [.eq (.var "m") (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "n") (.int 0)]
  priority := 19358
  description := "RUBI 4.1.12 #32"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:32" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#32"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.body rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.result rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.integrals rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.body (rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate])
  have g1 := hc _ (show rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate])
  rnorm [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Condition.Holds, Defined, eval, im, i2] at g0 g1
  have hf := hF.self_of_nhds
  rnorm [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, Defined, eval] at hf
  obtain ⟨⟨m,hm,dm⟩,⟨n,hn,dn⟩⟩ := hf
  have em := (I.toInt?_eq _ _).1 hm
  have en := (I.toInt?_eq _ _).1 hn
  have eh : env "n"*2⁻¹ = ((m+1:ℤ):𝕜) := by push_cast; linear_combination -g0 + em
  have ih := (I.toInt?_eq _ _).2 eh
  have twice : n=(m+1)*2 := by exact_mod_cast (show (n:𝕜)=((m+1:ℤ):𝕜)*2 by rw [←en,←eh]; ring)
  have hmt : m+1 < 0 → t≠0 := fun h => dm (by omega)
  have near : m+1<0 → ∀ᶠ w in 𝓝 t, w≠0 := fun h => continuousAt_id.eventually_ne (hmt h)
  have pow2 : t^n=(t^(m+1))^2 := by rw [twice,zpow_mul]; norm_num
  have hd := hasDerivAt_zpow (m+1) t (or_iff_not_imp_left.2 (fun hh => by by_contra! h; exact hh (hmt h)))
  rnorm [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, leftFactorOrSelf, Defined, eval, im, i2, hm, hn, ih]
  simp only [one_div, ih, Option.some.injEq, exists_eq_left']
  refine ⟨g1, ?_, _, hd, ?_⟩
  · by_cases h : m+1<0
    · exact (near h).mono fun _ hw _ => hw
    · exact Filter.Eventually.of_forall fun _ q => (h q).elim
  rw [pow2]
  push_cast
  simp only [add_sub_cancel_right]
  have factor : (2:𝕜)*(env "n")⁻¹*((m:𝕜)+1) = 1 := by field_simp [g1]; push_cast at eh; linear_combination -2*eh
  linear_combination - (t^m * I.cos (env "a"+env "b"*(t^(m+1))^2)) * (factor)

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.Holds .real := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.Holds .complex := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked) -/
def rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "n"))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9051
  description := "rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:43" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#43"

/-- rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked) -/
def rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "n") (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9069
  description := "rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction with NeQ[Multiply[Power[b, 2], Power[n, 2], Power[p, 2]], 0]; NeQ[Multiply[b, n, p], 0]; NeQ[p, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:44" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#44"

/-- rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction with NeQ[Multiply[d, n], 0] (numerically checked) -/
def rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:33"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.var "n")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.app2 .add (.var "m") (.int 1)) (.var "n"),
    .ne (.app2 .mul (.var "d") (.var "n")) (.int 0)]
  priority := 9084
  description := "rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction with NeQ[Multiply[d, n], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:33" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#33"

/-- rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy with NeQ[Multiply[d, n], 0] (numerically checked) -/
def rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.var "n"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.var "d") (.var "n")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))))))]
  independent := ["c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.app2 .add (.var "m") (.int 1)) (.var "n"),
    .ne (.app2 .mul (.var "d") (.var "n")) (.int 0)]
  priority := 9097
  description := "rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy with NeQ[Multiply[d, n], 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:34" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#34"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy with the non-degeneracy conditions of its result -/
def rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:45"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))), ("I2", .app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 1), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9181
  description := "rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy with the non-degeneracy conditions of its result"
  provenance := Section04_01_12.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:45" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#45"

/-- rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy with the non-degeneracy conditions of its result -/
def rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:46"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.var "p") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))), ("I2", .app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.pow (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p")))]
  independent := ["a", "b", "m", "n", "p"]
  conditions := [.gt (.var "p") (.int 1), .int (.var "n"), .gt (.var "n") (.int 0), .int (.var "m"), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0),
    .ne (.var "p") (.int 0)]
  priority := 9182
  description := "rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy with the non-degeneracy conditions of its result"
  provenance := Section04_01_12.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:46" "4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p.m#46"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.conditions rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.body rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.result rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA1
  have hA2 := hc (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA2
  have gp := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate])
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hqq : 1 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    exact ord _ _ (by simpa using gp)
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn
    rw [h_n] at gn
    exact ord _ _ (by simpa using gn)
  have hk : 2 * j - 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm
    rw [h_n, h_m] at gm
    have := ord (2 * j - 1) k (by push_cast; simpa [sub_eq_add_neg] using gm)
    exact this

  have hq0 : ¬ q < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hkj2 : ¬ k - j + 1 < 0 := by omega
  have ea : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ea' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq2 : I.toInt? (env "p" + 2) = some (q + 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.body → (q < 0 → I.sin (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, hk0, hj0] at h
    first | exact h | exact fun h' => h h' | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hM := hBody w hw
      simp [Defined, eval, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2]
      first | done | exact hM hq0 | exact fun h => hM (by omega) | exact ⟨hM hq0, hM hq0⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hM := hBody w hw
    simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hA0, hA1, hA2]
    first | done | exact hM hq0 | exact ⟨hM hq0, hM hq0⟩ | exact fun h => hM (by omega) | exact ⟨fun h => hM (by omega), fun h => hM (by omega)⟩ | (trace_state; sorry)
  · simp only [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hM0' := hBody t hF.self_of_nhds

    have hΦ1' : HasDerivAt (Φ "I1") (t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k - 2 * j) * I.sin (env "a" + env "b" * t ^ j) ^ q) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.body = t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ q := by
      simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set Pv := (env "p")⁻¹ with hPv_def
    have hU2 : (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simp_all)
    have hW1e : W1 = env "b" * env "n" * env "p" * W2 := by
      rw [hW1_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hPve : Pv = env "b" ^ 2 * env "n" ^ 2 * env "p" * W2 := by
      rw [hPv_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.result) =
        fun w => (env "m" + -1 * env "n" + 1) * w ^ (k - 2 * j + 1) * I.sin (env "a" + env "b" * w ^ j) ^ q * W2 + -1 * w ^ (k - j + 1) * I.cos (env "a" + env "b" * w ^ j) * I.sin (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * Pv * Φ "I1" w + -1 * (env "m" + -1 * env "n" + 1) * (env "m" + -1 * 2 * env "n" + 1) * W2 * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ea, ea', eb, eb', ep1, ep1', eq1, eq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hW2_def, hW1_def, hPv_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr (by omega))).const_mul _).const_add _
    have hMd := HasDerivAt.comp t (hs _) hin
    have hNd := HasDerivAt.comp t (hcs _) hin
    have hX1 := hasDerivAt_zpow (k - 2 * j + 1) t (Or.inr (by omega))
    have hX2 := hasDerivAt_zpow (k - j + 1) t (Or.inr (by omega))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((((hX1.const_mul _).mul hMq).mul_const W2).add ((((hX2.const_mul (-1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [show q - 1 - 1 = q - 2 by ring]
    have rM0 : I.sin (env "a" + env "b" * t ^ j) ^ q = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have rM1 : I.sin (env "a" + env "b" * t ^ j) ^ (q - 1) = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [rM0, rM1]
    generalize I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) = Rm
    have za : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → t ^ (a + b) = t ^ a * t ^ b := by
      intro a b ha hb
      lift a to ℕ using ha
      lift b to ℕ using hb
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have r1 : t ^ (k - 2 * j + 1) = t ^ (k - 2 * j) * t := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have r2 : t ^ (k - j) = t ^ (k - 2 * j) * t ^ j := by
      rw [← za _ _ (by omega) (by omega)]; congr 1; ring
    have r3 : t ^ (k - j + 1) = t ^ (k - 2 * j) * t ^ j * t := by
      rw [Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), r2]
    have r4 : t ^ k = t ^ (k - 2 * j) * t ^ j * t ^ j := by
      rw [← za _ _ (by omega) (by omega), ← za _ _ (by omega) (by omega)]; congr 1; ring
    have k1 : t ^ (j - 1) * t = t ^ j := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [r4, r3, r1, r2]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (k - 2 * j) = P0
    generalize t ^ (j - 1) = N1 at k1 ⊢
    generalize t ^ j = Xn at k1 ⊢
    rw [hW1e, hPve]
    clear_value W2 W1 Pv
    simp only [h_m, h_n, h_p] at hU2 ⊢
    push_cast
    linear_combination (-C^2*N1*P0*Rm*Xn*t + P0*Rm*Xn^2) * hU2 + (N1*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜)*t - N1*P0*Rm*Xn*t) * hpt + (C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜)*(q : 𝕜) - C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2*(q : 𝕜) + C*P0*Rm*S*W2*env "b"*(j : 𝕜)*(q : 𝕜) + P0*Rm*S^2*Xn + P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜) - P0*Rm*Xn) * k1

theorem rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.conditions rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.body rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.result rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA1
  have hA2 := hc (.ne (.var "p") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hA2
  have gp := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate])
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate])
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hqq : 1 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at gp
    rw [h_p] at gp
    exact ord _ _ (by simpa using gp)
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn
    rw [h_n] at gn
    exact ord _ _ (by simpa using gn)
  have hk : 2 * j - 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm
    rw [h_n, h_m] at gm
    have := ord (2 * j - 1) k (by push_cast; simpa [sub_eq_add_neg] using gm)
    exact this

  have hq0 : ¬ q < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hk0 : ¬ k < 0 := by omega
  have hj0 : ¬ j < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hkj2 : ¬ k - j + 1 < 0 := by omega
  have ea : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ea' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have eb' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ec' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ep1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have ep2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq1 : I.toInt? (env "p" + 1) = some (q + 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have eq2 : I.toInt? (env "p" + 2) = some (q + 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.body → (q < 0 → I.cos (env "a" + env "b" * w ^ j) ≠ 0) := by
    intro w h
    simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_m, hk_n, hk_p, hk0, hj0] at h
    first | exact h | exact fun h' => h h' | tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hM := hBody w hw
      simp [Defined, eval, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2]
      first | done | exact hM hq0 | exact fun h => hM (by omega) | exact ⟨hM hq0, hM hq0⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    have hM := hBody w hw
    simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ea, ea', eb, eb', ec, ec', ep1, ep1', ep2, ep2', eq1, eq2, hk0, hj0, hkj, hkj1, hkj2, hq0, hq1, hq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hA0, hA1, hA2]
    first | done | exact hM hq0 | exact ⟨hM hq0, hM hq0⟩ | exact fun h => hM (by omega) | exact ⟨fun h => hM (by omega), fun h => hM (by omega)⟩ | (trace_state; sorry)
  · simp only [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hM0' := hBody t hF.self_of_nhds

    have hΦ1' : HasDerivAt (Φ "I1") (t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ1 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hΦ2' : HasDerivAt (Φ "I2") (t ^ (k - 2 * j) * I.cos (env "a" + env "b" * t ^ j) ^ q) t := by
      convert hΦ2 using 1
      simp [eval, hk_m, hk_n, hk_p, ep2, ep2', eq2, ec, ec']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.body = t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ q := by
      simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set Pv := (env "p")⁻¹ with hPv_def
    have hU2 : (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2) * W2 = 1 := by rw [hW2_def]; exact mul_inv_cancel₀ (by simp_all)
    have hW1e : W1 = env "b" * env "n" * env "p" * W2 := by
      rw [hW1_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hPve : Pv = env "b" ^ 2 * env "n" ^ 2 * env "p" * W2 := by
      rw [hPv_def, hW2_def]
      simp only [h_n, h_p] at hA0 hA1 hA2 ⊢
      casesm* _ ∧ _
      first | (field_simp; done) | (field_simp; ring)
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.result) =
        fun w => (env "m" + -1 * env "n" + 1) * w ^ (k - 2 * j + 1) * I.cos (env "a" + env "b" * w ^ j) ^ q * W2 + 1 * w ^ (k - j + 1) * I.sin (env "a" + env "b" * w ^ j) * I.cos (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * Pv * Φ "I1" w + -1 * (env "m" + -1 * env "n" + 1) * (env "m" + -1 * 2 * env "n" + 1) * W2 * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, ea, ea', eb, eb', ep1, ep1', eq1, eq2, Toolkit.toInt_neg_one, Toolkit.toInt_two, hW2_def, hW1_def, hPv_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr (by omega))).const_mul _).const_add _
    have hMd := HasDerivAt.comp t (hcs _) hin
    have hNd := HasDerivAt.comp t (hs _) hin
    have hX1 := hasDerivAt_zpow (k - 2 * j + 1) t (Or.inr (by omega))
    have hX2 := hasDerivAt_zpow (k - j + 1) t (Or.inr (by omega))
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((((hX1.const_mul _).mul hMq).mul_const W2).add ((((hX2.const_mul (1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [show q - 1 - 1 = q - 2 by ring]
    have rM0 : I.cos (env "a" + env "b" * t ^ j) ^ q = I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) * I.cos (env "a" + env "b" * t ^ j) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have rM1 : I.cos (env "a" + env "b" * t ^ j) ^ (q - 1) = I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [rM0, rM1]
    generalize I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) = Rm
    have za : ∀ a b : ℤ, 0 ≤ a → 0 ≤ b → t ^ (a + b) = t ^ a * t ^ b := by
      intro a b ha hb
      lift a to ℕ using ha
      lift b to ℕ using hb
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    have r1 : t ^ (k - 2 * j + 1) = t ^ (k - 2 * j) * t := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have r2 : t ^ (k - j) = t ^ (k - 2 * j) * t ^ j := by
      rw [← za _ _ (by omega) (by omega)]; congr 1; ring
    have r3 : t ^ (k - j + 1) = t ^ (k - 2 * j) * t ^ j * t := by
      rw [Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), r2]
    have r4 : t ^ k = t ^ (k - 2 * j) * t ^ j * t ^ j := by
      rw [← za _ _ (by omega) (by omega), ← za _ _ (by omega) (by omega)]; congr 1; ring
    have k1 : t ^ (j - 1) * t = t ^ j := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [r4, r3, r1, r2]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (k - 2 * j) = P0
    generalize t ^ (j - 1) = N1 at k1 ⊢
    generalize t ^ j = Xn at k1 ⊢
    rw [hW1e, hPve]
    clear_value W2 W1 Pv
    simp only [h_m, h_n, h_p] at hU2 ⊢
    push_cast
    linear_combination (-N1*P0*Rm*S^2*Xn*t + P0*Rm*Xn^2) * hU2 + (N1*P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜)*t - P0*Rm*Xn^2) * hpt + (-C*P0*Rm*S*W2*env "b"*(k : 𝕜)*(j : 𝕜)*(q : 𝕜) + C*P0*Rm*S*W2*env "b"*(j : 𝕜)^2*(q : 𝕜) - C*P0*Rm*S*W2*env "b"*(j : 𝕜)*(q : 𝕜) - P0*Rm*S^2*Xn + P0*Rm*W2*Xn*env "b"^2*(j : 𝕜)^2*(q : 𝕜)) * k1

theorem rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

theorem rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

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

theorem rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.conditions rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.body rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.result rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℝ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p] at ht
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℝ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Real.hasDerivAt_sin _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul (-(env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Real.sin (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Real.sin (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Real.cos (env "a" + env "b" * t ^ kn) = C
      generalize Real.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (-((kp : _) * Q * C * env "b")) * hkey

theorem rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.conditions rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.body rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.result rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℂ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p] at ht
    simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℂ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Complex.hasDerivAt_sin _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul (-(env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rubi04_01_12Rule043XPowerTimesPowerOfSinOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Complex.sin (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Complex.sin (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Complex.cos (env "a" + env "b" * t ^ kn) = C
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (-((kp : _) * Q * C * env "b")) * hkey

theorem rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.conditions rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.body rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.result rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℝ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p] at ht
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℝ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Real.hasDerivAt_cos _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul ((env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Real.cos (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Real.cos (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Real.sin (env "a" + env "b" * t ^ kn) = C
      generalize Real.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (((kp : _) * Q * C * env "b")) * hkey

theorem rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.conditions rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.body rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.result rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have hkp : env "p" = (kp : ℂ) := (intValue?_eq_some_iff _ _).1 hk_p
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have p1 : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have p1' : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkp]; push_cast; ring)
  have hp1 : 1 < kp := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkp] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hmn : km + kn = 0 := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    exact_mod_cast (show ((km + kn : ℤ) : ℂ) = 0 by push_cast; linear_combination h)
  have hn1 : kn ≠ 1 := by
    have h := hc (.ne (.var "n") (.int 1)) (by simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction])
    simp [Condition.Holds, Defined, eval, hkn] at h
    intro h1; apply h; simp [h1]
  have hm1 : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, p1, p1'] at hw ⊢
    have : ¬ kp - 1 < 0 := by omega
    have : ¬ kp < 1 := by omega
    first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, hk_p, m1, im1] at hw ⊢
    have : ¬ km + 1 < 0 → True := fun _ => trivial
    have hm' : ¬ env "m" + 1 = 0 := by rw [hkm]; exact hm1
    exact ⟨⟨fun h => hw.1 (by omega), hw.2⟩, hm'⟩
  · simp only [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p] at ht
    simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, p1, p1'] at hΦ
    have hor : t ≠ 0 ∨ kn = 0 := by
      rcases eq_or_ne t 0 with h | h
      · right; by_contra hk
        rcases lt_or_gt_of_ne hk with hk | hk
        · exact (ht.2.1 hk) h
        · exact (ht.1 (by omega)) h
      · exact Or.inl h
    have hkey : (kn : ℂ) * (t ^ (km + 1) * t ^ (kn - 1)) = kn := by
      rcases hor with h | h
      · rw [← zpow_add₀ h, show km + 1 + (kn - 1) = 0 by omega, zpow_zero, mul_one]
      · subst h; simp
    have hX := hasDerivAt_zpow (km + 1) t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))
    have hu := ((hasDerivAt_zpow kn t (by rcases hor with h | h; exact Or.inl h; exact Or.inr (by omega))).const_mul (env "b")).const_add (env "a")
    have hSp := (hasDerivAt_zpow kp _ (Or.inr (by omega))).comp t ((Complex.hasDerivAt_cos _).comp t hu)
    have hF0 := ((hX.mul hSp).mul_const (env "m" + 1)⁻¹).add
      (hΦ.const_mul ((env "b" * env "n" * env "p") * (env "m" + 1)⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, hk_p, m1, p1, p1', im1, Function.comp_def]; try ring
    · simp [rubi04_01_12Rule044XPowerTimesPowerOfCosOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, hk_p, Function.comp_def]
      rw [hkm, hkn, hkp]
      generalize Complex.cos (env "a" + env "b" * t ^ kn) ^ (kp - 1) = Q
      generalize Complex.cos (env "a" + env "b" * t ^ kn) ^ kp = P
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = C
      generalize Complex.sin (env "a" + env "b" * t ^ kn) = S
      field_simp
      linear_combination (((kp : _) * Q * C * env "b")) * hkey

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.12 #33** with `d n ≠ 0`, `n > 0` and `m + 1 > n`: integration by parts, `e^(n-1) (e x)^(m-n+1) x^(n-1) = (e x)^m`. -/
theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.conditions rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.body rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.result rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW : env "d" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg1 := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate])
  have hg2 := hc (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, Defined, eval, hk_n] at h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, Defined, eval, hk_n, hk_m] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg1
    rw [h_n] at hg1
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg1
    exact_mod_cast (hlt _ _).1 h'
  have hjk : j < k + 1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg2
    rw [h_n, h_m] at hg2
    have h' : I.lt ((j : ℚ) : 𝕜) ((((k + 1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hg2
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3 : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hk_n, e2, e2']
      first | done | (refine ⟨?_, ?_⟩ <;> intro h <;> omega) | (intro h; omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_n, e1, e3, e1', e3', Toolkit.toInt_neg_one]
      exact ⟨⟨⟨⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩, hW'⟩,
        fun h => absurd h (by omega), hW'⟩
  · simp only [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ (k - j) * I.cos (env "c" + env "d" * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.body = (env "e" * t) ^ k * I.sin (env "c" + env "d" * t ^ j) := by
      simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, eval, hk_n, hk_m]
    set u := (env "d" * env "n")⁻¹ with hu_def
    have hU : env "d" * env "n" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.result) =
        fun w => -1 * env "e" ^ (j - 1) * (env "e" * w) ^ (k - j + 1) * I.cos (env "c" + env "d" * w ^ j) * u + env "e" ^ j * (env "m" + -1 * env "n" + 1) * u * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hk_n, e1, e3, e1', e3', Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "c" + env "d" * w ^ j)) (env "d" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr hj.le)).const_mul (env "d")).const_add (env "c")
    have hGd := HasDerivAt.comp t (hcs _) hin
    have hpow : HasDerivAt (fun w => (env "e" * w) ^ (k - j + 1)) (((k - j + 1 : ℤ) : 𝕜) * (env "e" * t) ^ (k - j + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k - j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "e"))
    refine ((((hpow.const_mul (-1 * env "e" ^ (j - 1))).mul hGd).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEk : (env "e" * t) ^ k = (env "e" * t) ^ (k - j) * (env "e" * t) * (env "e" ^ (j - 1) * t ^ (j - 1)) := by
      rw [← mul_zpow, ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1; ring
    have hE1 : (env "e" * t) ^ (k - j + 1) = (env "e" * t) ^ (k - j) * (env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have hej : env "e" ^ j = env "e" ^ (j - 1) * env "e" := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hEk, hE1, hej]
    generalize (env "e" * t) ^ (k - j) = R
    generalize env "e" ^ (j - 1) = ej1
    generalize t ^ (j - 1) = tj1
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (R * env "e" * t * ej1 * tj1 * I.sin (env "c" + env "d" * t ^ j)) * hU

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.Holds .real :=
  rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.Holds .complex :=
  rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

/-- **4.1.12 #34** with `d n ≠ 0`, `n > 0` and `m + 1 > n`: integration by parts, `e^(n-1) (e x)^(m-n+1) x^(n-1) = (e x)^m`. -/
theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.conditions rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.body rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.result rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hc t hF
  have hW : env "d" * env "n" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.var "n")) (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg1 := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate])
  have hg2 := hc (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate])
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_n] at h
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, Defined, eval, hk_n, hk_m] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg1
    rw [h_n] at hg1
    have h' : I.lt ((((0 : ℤ)) : ℚ) : 𝕜) ((j : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg1
    exact_mod_cast (hlt _ _).1 h'
  have hjk : j < k + 1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg2
    rw [h_n, h_m] at hg2
    have h' : I.lt ((j : ℚ) : 𝕜) ((((k + 1 : ℤ)) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hg2
    exact_mod_cast (hlt _ _).1 h'
  have e1 : I.toInt? (env "n" + -1 * 1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2 : I.toInt? (env "m" + -1 * env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3 : I.toInt? (env "m" + -1 * env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e1' : I.toInt? (env "n" + -1) = some (j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have e2' : I.toInt? (env "m" + -env "n") = some (k - j) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have e3' : I.toInt? (env "m" + -env "n" + 1) = some (k - j + 1) := (I.toInt?_eq _ _).2 (by rw [h_n, h_m]; push_cast; ring)
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact Eventually.of_forall fun w => by
      simp [Defined, eval, hk_n, e2, e2']
      first | done | (refine ⟨?_, ?_⟩ <;> intro h <;> omega) | (intro h; omega) | (trace_state; sorry)
  · exact Eventually.of_forall fun w => by
      simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_n, e1, e3, e1', e3', Toolkit.toInt_neg_one]
      exact ⟨⟨⟨⟨fun h => absurd h (by omega), fun h => absurd h (by omega)⟩, fun h => absurd h (by omega)⟩, hW'⟩,
        fun h => absurd h (by omega), hW'⟩
  · simp only [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "e" * t) ^ (k - j) * I.sin (env "c" + env "d" * t ^ j)) t := by
      convert hΦ using 1
      simp [eval, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.body = (env "e" * t) ^ k * I.cos (env "c" + env "d" * t ^ j) := by
      simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, eval, hk_n, hk_m]
    set u := (env "d" * env "n")⁻¹ with hu_def
    have hU : env "d" * env "n" * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.result) =
        fun w => env "e" ^ (j - 1) * (env "e" * w) ^ (k - j + 1) * I.sin (env "c" + env "d" * w ^ j) * u + -1 * env "e" ^ j * (env "m" + -1 * env "n" + 1) * u * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, hk_n, e1, e3, e1', e3', Toolkit.toInt_neg_one, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "c" + env "d" * w ^ j)) (env "d" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t (Or.inr hj.le)).const_mul (env "d")).const_add (env "c")
    have hGd := HasDerivAt.comp t (hs _) hin
    have hpow : HasDerivAt (fun w => (env "e" * w) ^ (k - j + 1)) (((k - j + 1 : ℤ) : 𝕜) * (env "e" * t) ^ (k - j + 1 - 1) * (env "e" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k - j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "e"))
    refine ((((hpow.const_mul (env "e" ^ (j - 1))).mul hGd).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hEk : (env "e" * t) ^ k = (env "e" * t) ^ (k - j) * (env "e" * t) * (env "e" ^ (j - 1) * t ^ (j - 1)) := by
      rw [← mul_zpow, ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← zpow_add' (Or.inr (Or.inl (by omega)))]
      congr 1; ring
    have hE1 : (env "e" * t) ^ (k - j + 1) = (env "e" * t) ^ (k - j) * (env "e" * t) := Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))
    have hej : env "e" ^ j = env "e" ^ (j - 1) * env "e" := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hEk, hE1, hej]
    generalize (env "e" * t) ^ (k - j) = R
    generalize env "e" ^ (j - 1) = ej1
    generalize t ^ (j - 1) = tj1
    clear_value u
    simp only [h_m, h_n] at hU ⊢
    push_cast
    linear_combination (R * env "e" * t * ej1 * tj1 * I.cos (env "c" + env "d" * t ^ j)) * hU

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.Holds .real :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.Holds .complex :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Integration by parts: `∫ (e x)^m sin(c + d xⁿ)`, for `m < -1` and `n > 0`. -/
theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) :
    ReductionHolds I "x" rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.conditions rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.body rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.result
      rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.integrals := by
  intro env hc t hF
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction])
  have hgn := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, Defined, eval, hkn] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hmlt : m < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hm1c : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hnc : I.toInt? (n : 𝕜) = some n := I.toInt?_cast n
  have hmc : I.toInt? (m : 𝕜) = some m := I.toInt?_cast m
  have hmnc : I.toInt? ((m : 𝕜) + (n : 𝕜)) = some (m + n) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.body →
      env "e" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, Defined, eval, hkm, hkn] at h
    exact h.1 (by omega)
  obtain ⟨he, ht0⟩ := hD t hF.self_of_nhds
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [Defined, eval, hm, hn, hmnc, hnc, he', hw0]
  · filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, he', hw0, hm, hn, hm1c, hnc, hm1',
      zpow_ne_zero]
  · simp only [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.result) = fun w =>
          (env "e" * w) ^ (m + 1) * I.sin (env "c" + env "d" * w ^ n) * (env "e" * ((m : 𝕜) + 1))⁻¹ +
          -1 * env "d" * (n : 𝕜) * (env "e" ^ n * ((m : 𝕜) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, hm, hn, hm1c, hnc]
    rw [hfun]
    have hew : env "e" * t ≠ 0 := mul_ne_zero he ht0
    have hA : HasDerivAt (fun w => (env "e" * w) ^ (m + 1))
        (((m : 𝕜) + 1) * (env "e" * t) ^ m * env "e") t := by
      have := (hasDerivAt_zpow (m + 1) (env "e" * t) (Or.inl hew)).comp t
        ((hasDerivAt_id t).const_mul (env "e"))
      simp only [mul_one, add_sub_cancel_right] at this
      convert this using 1 <;> first | rfl | (push_cast; ring)
    have hB : HasDerivAt (fun w => I.sin (env "c" + env "d" * w ^ n))
        (I.cos (env "c" + env "d" * t ^ n) * (env "d" * ((n : 𝕜) * t ^ (n - 1)))) t := by
      have := (hs (env "c" + env "d" * t ^ n)).comp t
        (((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "d")).const_add (env "c"))
      convert this using 1 <;> first | rfl | (push_cast; ring)
    refine (((hA.mul hB).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction, eval, hm, hn, hmnc, hnc, hmc]
    simp only [zpow_add₀ hew, mul_zpow, zpow_sub_one₀ ht0, zpow_one]
    field_simp
    ring

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.Holds .real :=
  rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin

theorem rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction.Holds .complex :=
  rubi04_01_12Rule037XPowerTimesSinOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin

/-- Integration by parts: `∫ (e x)^m cos(c + d xⁿ)`, for `m < -1` and `n > 0`. -/
theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u) :
    ReductionHolds I "x" rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.conditions rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.body rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.result
      rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.integrals := by
  intro env hc t hF
  have hgm := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction])
  have hgn := hc (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, Defined, eval, hkn] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hmlt : m < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) ((-1 : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hm1 : I.toInt? (env "m" + 1) = some (m + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hm]; push_cast; ring)
  have hmn : I.toInt? (env "m" + env "n") = some (m + n) :=
    (I.toInt?_eq _ _).2 (by rw [hm, hn]; push_cast; ring)
  have hm1c : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hnc : I.toInt? (n : 𝕜) = some n := I.toInt?_cast n
  have hmc : I.toInt? (m : 𝕜) = some m := I.toInt?_cast m
  have hmnc : I.toInt? ((m : 𝕜) + (n : 𝕜)) = some (m + n) := (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.body →
      env "e" ≠ 0 ∧ w ≠ 0 := by
    intro w h
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, Defined, eval, hkm, hkn] at h
    exact h.1 (by omega)
  obtain ⟨he, ht0⟩ := hD t hF.self_of_nhds
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [Defined, eval, hm, hn, hmnc, hnc, he', hw0]
  · filter_upwards [hF] with w hw
    obtain ⟨he', hw0⟩ := hD w hw
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, he', hw0, hm, hn, hm1c, hnc, hm1',
      zpow_ne_zero]
  · simp only [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.result) = fun w =>
          (env "e" * w) ^ (m + 1) * I.cos (env "c" + env "d" * w ^ n) * (env "e" * ((m : 𝕜) + 1))⁻¹ +
          env "d" * (n : 𝕜) * (env "e" ^ n * ((m : 𝕜) + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, hm, hn, hm1c, hnc]
    rw [hfun]
    have hew : env "e" * t ≠ 0 := mul_ne_zero he ht0
    have hA : HasDerivAt (fun w => (env "e" * w) ^ (m + 1))
        (((m : 𝕜) + 1) * (env "e" * t) ^ m * env "e") t := by
      have := (hasDerivAt_zpow (m + 1) (env "e" * t) (Or.inl hew)).comp t
        ((hasDerivAt_id t).const_mul (env "e"))
      simp only [mul_one, add_sub_cancel_right] at this
      convert this using 1 <;> first | rfl | (push_cast; ring)
    have hB : HasDerivAt (fun w => I.cos (env "c" + env "d" * w ^ n))
        (-I.sin (env "c" + env "d" * t ^ n) * (env "d" * ((n : 𝕜) * t ^ (n - 1)))) t := by
      have := (hs (env "c" + env "d" * t ^ n)).comp t
        (((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "d")).const_add (env "c"))
      convert this using 1 <;> first | rfl | (push_cast; ring)
    refine (((hA.mul hB).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction, eval, hm, hn, hmnc, hnc, hmc]
    simp only [zpow_add₀ hew, mul_zpow, zpow_sub_one₀ ht0, zpow_one]
    field_simp
    ring

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.Holds .real :=
  rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_cos

theorem rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction.Holds .complex :=
  rubi04_01_12Rule038XPowerTimesCosOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_cos

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `∫ x^m sinᵖ(a + b xⁿ)` integrated by parts twice, for integers `p ≥ 2`,
`n > 0`, `m < -2n + 1` and `m + n + 1 ≠ 0`. -/
theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u)
    (hc : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hsc : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.conditions rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.body
      rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.result rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction])
  have hgn := hcond (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction])
  have hgm := hcond (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "n")) (.int 1)) (.var "m"))
    (by simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction])
  have hne := hcond (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0))
    (by simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, hkp] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hplt : 1 < p := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((1 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_one]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hmlt : m < -2 * n + 1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm, hn] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) (((-2 * n + 1 : ℤ) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hmn1' : (m : 𝕜) + n + 1 ≠ 0 := by
    have := hne.2.2
    simpa [eval, hm, hn] using this
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨(p - 2).toNat, by omega⟩
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((m : 𝕜) + n + 1) = some (m + n + 1) := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((m : 𝕜) + 2 * n) = some (m + 2 * n) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? ((k : 𝕜) + 2 + -1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e5 : I.toInt? ((k : 𝕜) + 2 - 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e6 : I.toInt? ((k : 𝕜) + 2 + -2) = some k := T _ _ (by push_cast; ring)
  have e7 : I.toInt? ((k : 𝕜) + 2 - 2) = some k := T _ _ (by push_cast; ring)
  have e8 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e9 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have e10 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := T _ _ (by push_cast; ring)
  have z2 : ∀ x : 𝕜, x ^ ((k : ℤ) + 2) = x ^ (k + 2) := fun x => by
    rw [show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk2 : ¬ ((k : ℤ) + 2 < 0) := by omega
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.body → w ≠ 0 := by
    intro w h
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, hkm, hkn, hkp] at h
    exact h.1 (by omega)
  have ht0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have hw0 := hD w hw
      simp [Defined, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, Toolkit.toInt_two I,
        Toolkit.toInt_neg_one I, hw0]
  · filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hw0, hm, hn, hp,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, hm1', hmn1', zpow_ne_zero]
  · simp only [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.result) = fun w =>
          w ^ (m + 1) * I.sin (env "a" + env "b" * w ^ n) ^ (k + 2) * ((m : 𝕜) + 1)⁻¹ +
          -1 * env "b" * (n : 𝕜) * ((k : 𝕜) + 2) * w ^ (m + n + 1) *
            I.cos (env "a" + env "b" * w ^ n) * I.sin (env "a" + env "b" * w ^ n) ^ (k + 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ +
          -1 * env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) ^ 2 *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I1" w +
          env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) * ((k : 𝕜) + 2 - 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hm, hn, hp, e1, e2, e3, e4,
        e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2]
      try ring_nf
      try simp
    rw [hfun]
    set u : 𝕜 → 𝕜 := fun w => env "a" + env "b" * w ^ n with hu
    have hU : HasDerivAt u (env "b" * ((n : 𝕜) * t ^ (n - 1))) t := by
      have := ((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "b")).const_add (env "a")
      convert this using 1
    have hA : HasDerivAt (fun w : 𝕜 => w ^ (m + 1)) (((m : 𝕜) + 1) * t ^ m) t := by
      have := hasDerivAt_zpow (m + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hB : HasDerivAt (fun w : 𝕜 => w ^ (m + n + 1)) (((m : 𝕜) + n + 1) * t ^ (m + n)) t := by
      have := hasDerivAt_zpow (m + n + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hS : HasDerivAt (fun w => I.sin (u w)) (I.cos (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hs (u t)).comp t hU
    have hC : HasDerivAt (fun w => I.cos (u w)) (-I.sin (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hc (u t)).comp t hU
    have hS2 := hS.pow (k + 2)
    have hS1 := hS.pow (k + 1)
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at hS2 hS1
    refine (((((hA.mul hS2).mul_const _).add
      ((((hB.const_mul (-1 * env "b" * (n : 𝕜) * ((k : 𝕜) + 2))).mul hC).mul hS1).mul_const _)).add
      (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2,
      Toolkit.toInt_two I, Toolkit.toInt_neg_one I, u]
    have h2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, zpow_add₀ ht0]
    simp only [zpow_add₀ ht0, zpow_sub_one₀ ht0, zpow_one, h2n]
    have h1 := mul_inv_cancel₀ hm1'
    have h2 := mul_inv_cancel₀ hmn1'
    have h3 := mul_inv_cancel₀ ht0
    have hsc' := hsc (env "a" + env "b" * t ^ n)
    set s := I.sin (env "a" + env "b" * t ^ n)
    set c := I.cos (env "a" + env "b" * t ^ n)
    set X := t ^ m
    set Y := t ^ n
    set ti := t⁻¹
    set i1 := ((m : 𝕜) + 1)⁻¹
    set i2 := ((m : 𝕜) + n + 1)⁻¹
    set K := (k : 𝕜)
    set N := (n : 𝕜)
    set M := (m : 𝕜)
    set B := env "b"
    linear_combination (-X*s ^ k*(-K^2*N*Y^2*B^2*c^2*i2*t*ti - K^2*N*Y^2*B^2*i2*s^2 + K^2*N*Y^2*B^2*i2 - 3*K*N*Y^2*B^2*c^2*i2*t*ti + K*N*Y^2*B^2*i2*s^2*t*ti - 4*K*N*Y^2*B^2*i2*s^2 + 3*K*N*Y^2*B^2*i2 - 2*N*Y^2*B^2*c^2*i2*t*ti + 2*N*Y^2*B^2*i2*s^2*t*ti - 4*N*Y^2*B^2*i2*s^2 + 2*N*Y^2*B^2*i2 - s^2)) * h1 +
      (X*Y*B*s ^ k*(K + 2)*(-K*N*Y*B*c^2*i1*t*ti - K*N*Y*B*i1*s^2 + K*N*Y*B*i1 + K*Y*B*c^2*t*ti + K*Y*B*s^2 - K*Y*B - N*Y*B*c^2*i1*t*ti + N*Y*B*i1*s^2*t*ti - 2*N*Y*B*i1*s^2 + N*Y*B*i1 - N*c*i1*s + Y*B*c^2*t*ti - Y*B*s^2*t*ti + 2*Y*B*s^2 - Y*B)) * h2 +
      (X*Y*B*s ^ k*(K + 2)*(-K*M*Y*B*c^2*i2 - K*N*Y*B*c^2*i1 - K*Y*B*c^2*i2 + K*Y*B*c^2 - M*Y*B*c^2*i2 + M*Y*B*i2*s^2 - N*Y*B*c^2*i1 + N*Y*B*i1*s^2 + N*c*i1*s - Y*B*c^2*i2 + Y*B*c^2 + Y*B*i2*s^2 - Y*B*s^2)) * h3 +
      (-X*Y^2*B^2*s ^ k*(K + 1)*(K + 2)*(M*i2 + N*i1 + i2 - 1)) * hsc'

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.Holds .real :=
  rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction.Holds .complex :=
  rubi04_01_12Rule049XPowerTimesPowerOfSinOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin
    Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

/-- `∫ x^m cosᵖ(a + b xⁿ)` integrated by parts twice, for integers `p ≥ 2`,
`n > 0`, `m < -2n + 1` and `m + n + 1 ≠ 0`. -/
theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜)
    (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u)
    (hc : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hsc : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.conditions rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.body
      rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.result rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.integrals := by
  intro env hcond t hF
  have hgp := hcond (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction])
  have hgn := hcond (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction])
  have hgm := hcond (.gt (.app2 .add (.app2 .mul (.int (-2)) (.var "n")) (.int 1)) (.var "m"))
    (by simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction])
  have hne := hcond (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0))
    (by simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, hkn] at h
  rcases hkp : I.toInt? (env "p") with _ | p
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, hkp] at h
  have hm := Toolkit.eq_intCast_of_toInt hkm
  have hn := Toolkit.eq_intCast_of_toInt hkn
  have hp := Toolkit.eq_intCast_of_toInt hkp
  have hplt : 1 < p := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgp
    rw [hp] at hgp
    have h' : I.lt ((1 : ℚ) : 𝕜) ((p : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_one]; simpa using hgp
    exact_mod_cast (hlt _ _).1 h'
  have hnpos : 0 < n := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgn
    rw [hn] at hgn
    have h' : I.lt ((0 : ℚ) : 𝕜) ((n : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_zero]; simpa using hgn
    exact_mod_cast (hlt _ _).1 h'
  have hmlt : m < -2 * n + 1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at hgm
    rw [hm, hn] at hgm
    have h' : I.lt ((m : ℚ) : 𝕜) (((-2 * n + 1 : ℤ) : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; push_cast; simpa using hgm
    exact_mod_cast (hlt _ _).1 h'
  have hmn1' : (m : 𝕜) + n + 1 ≠ 0 := by
    have := hne.2.2
    simpa [eval, hm, hn] using this
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, p = k + 2 := ⟨(p - 2).toNat, by omega⟩
  have hm1' : (m : 𝕜) + 1 ≠ 0 := by
    have : (m : 𝕜) + 1 = ((m + 1 : ℤ) : 𝕜) := by push_cast; ring
    rw [this]; exact_mod_cast (show m + 1 ≠ 0 by omega)
  have T : ∀ (v : 𝕜) (z : ℤ), v = (z : 𝕜) → I.toInt? v = some z :=
    fun v z h => (I.toInt?_eq _ _).2 h
  have e1 : I.toInt? ((m : 𝕜) + 1) = some (m + 1) := T _ _ (by push_cast; ring)
  have e2 : I.toInt? ((m : 𝕜) + n + 1) = some (m + n + 1) := T _ _ (by push_cast; ring)
  have e3 : I.toInt? ((m : 𝕜) + 2 * n) = some (m + 2 * n) := T _ _ (by push_cast; ring)
  have e4 : I.toInt? ((k : 𝕜) + 2 + -1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e5 : I.toInt? ((k : 𝕜) + 2 - 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e6 : I.toInt? ((k : 𝕜) + 2 + -2) = some k := T _ _ (by push_cast; ring)
  have e7 : I.toInt? ((k : 𝕜) + 2 - 2) = some k := T _ _ (by push_cast; ring)
  have e8 : I.toInt? ((k : 𝕜) + 1) = some (k + 1) := T _ _ (by push_cast; ring)
  have e9 : I.toInt? (k : 𝕜) = some k := T _ _ (by push_cast; ring)
  have e10 : I.toInt? ((k : 𝕜) + 2) = some (k + 2) := T _ _ (by push_cast; ring)
  have z2 : ∀ x : 𝕜, x ^ ((k : ℤ) + 2) = x ^ (k + 2) := fun x => by
    rw [show ((k : ℤ) + 2) = ((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have z1 : ∀ x : 𝕜, x ^ ((k : ℤ) + 1) = x ^ (k + 1) := fun x => by
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hk2 : ¬ ((k : ℤ) + 2 < 0) := by omega
  have hk1 : ¬ ((k : ℤ) + 1 < 0) := by omega
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.body → w ≠ 0 := by
    intro w h
    simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, hkm, hkn, hkp] at h
    exact h.1 (by omega)
  have ht0 := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      have hw0 := hD w hw
      simp [Defined, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, Toolkit.toInt_two I,
        Toolkit.toInt_neg_one I, hw0]
  · filter_upwards [hF] with w hw
    have hw0 := hD w hw
    simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hw0, hm, hn, hp,
      e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, hm1', hmn1', zpow_ne_zero]
  · simp only [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.integrals.map (·.1)) Φ "x" w)
        rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.result) = fun w =>
          w ^ (m + 1) * I.cos (env "a" + env "b" * w ^ n) ^ (k + 2) * ((m : 𝕜) + 1)⁻¹ +
          env "b" * (n : 𝕜) * ((k : 𝕜) + 2) * w ^ (m + n + 1) *
            I.sin (env "a" + env "b" * w ^ n) * I.cos (env "a" + env "b" * w ^ n) ^ (k + 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ +
          -1 * env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) ^ 2 *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I1" w +
          env "b" ^ 2 * (n : 𝕜) ^ 2 * ((k : 𝕜) + 2) * ((k : 𝕜) + 2 - 1) *
            (((m : 𝕜) + 1) * ((m : 𝕜) + n + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one I, Toolkit.toInt_two I, hm, hn, hp, e1, e2, e3, e4,
        e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2]
      try ring_nf
      try simp
    rw [hfun]
    set u : 𝕜 → 𝕜 := fun w => env "a" + env "b" * w ^ n with hu
    have hU : HasDerivAt u (env "b" * ((n : 𝕜) * t ^ (n - 1))) t := by
      have := ((hasDerivAt_zpow n t (Or.inl ht0)).const_mul (env "b")).const_add (env "a")
      convert this using 1
    have hA : HasDerivAt (fun w : 𝕜 => w ^ (m + 1)) (((m : 𝕜) + 1) * t ^ m) t := by
      have := hasDerivAt_zpow (m + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hB : HasDerivAt (fun w : 𝕜 => w ^ (m + n + 1)) (((m : 𝕜) + n + 1) * t ^ (m + n)) t := by
      have := hasDerivAt_zpow (m + n + 1) t (Or.inl ht0)
      convert this using 1; push_cast; simp
    have hS : HasDerivAt (fun w => I.sin (u w)) (I.cos (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hs (u t)).comp t hU
    have hC : HasDerivAt (fun w => I.cos (u w)) (-I.sin (u t) * (env "b" * ((n : 𝕜) * t ^ (n - 1)))) t :=
      (hc (u t)).comp t hU
    have hS2 := hC.pow (k + 2)
    have hS1 := hC.pow (k + 1)
    simp only [Nat.add_sub_cancel, show k + 2 - 1 = k + 1 by omega] at hS2 hS1
    refine (((((hA.mul hS2).mul_const _).add
      ((((hB.const_mul (env "b" * (n : 𝕜) * ((k : 𝕜) + 2))).mul hS).mul hS1).mul_const _)).add
      (hΦ1.const_mul _)).add (hΦ2.const_mul _)).congr_deriv ?_
    simp [rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction, eval, hm, hn, hp, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, I.toInt?_cast, hk1, hk2, z1, z2,
      Toolkit.toInt_two I, Toolkit.toInt_neg_one I, u]
    have h2n : t ^ (2 * n) = t ^ n * t ^ n := by rw [two_mul, zpow_add₀ ht0]
    simp only [zpow_add₀ ht0, zpow_sub_one₀ ht0, zpow_one, h2n]
    have h1 := mul_inv_cancel₀ hm1'
    have h2 := mul_inv_cancel₀ hmn1'
    have h3 := mul_inv_cancel₀ ht0
    have hsc' := hsc (env "a" + env "b" * t ^ n)
    set s := I.sin (env "a" + env "b" * t ^ n)
    set c := I.cos (env "a" + env "b" * t ^ n)
    set X := t ^ m
    set Y := t ^ n
    set ti := t⁻¹
    set i1 := ((m : 𝕜) + 1)⁻¹
    set i2 := ((m : 𝕜) + n + 1)⁻¹
    set K := (k : 𝕜)
    set N := (n : 𝕜)
    set M := (m : 𝕜)
    set B := env "b"
    linear_combination (X*c ^ k*(B^2*K^2*N*Y^2*c^2*i2 + B^2*K^2*N*Y^2*i2*s^2*t*ti - B^2*K^2*N*Y^2*i2 - B^2*K*N*Y^2*c^2*i2*t*ti + 4*B^2*K*N*Y^2*c^2*i2 + 3*B^2*K*N*Y^2*i2*s^2*t*ti - 3*B^2*K*N*Y^2*i2 - 2*B^2*N*Y^2*c^2*i2*t*ti + 4*B^2*N*Y^2*c^2*i2 + 2*B^2*N*Y^2*i2*s^2*t*ti - 2*B^2*N*Y^2*i2 + c^2)) * h1 +
      (-B*X*Y*c ^ k*(K + 2)*(B*K*N*Y*c^2*i1 + B*K*N*Y*i1*s^2*t*ti - B*K*N*Y*i1 - B*K*Y*c^2 - B*K*Y*s^2*t*ti + B*K*Y - B*N*Y*c^2*i1*t*ti + 2*B*N*Y*c^2*i1 + B*N*Y*i1*s^2*t*ti - B*N*Y*i1 + B*Y*c^2*t*ti - 2*B*Y*c^2 - B*Y*s^2*t*ti + B*Y - N*c*i1*s)) * h2 +
      (-B*X*Y*c ^ k*(K + 2)*(B*K*M*Y*i2*s^2 + B*K*N*Y*i1*s^2 + B*K*Y*i2*s^2 - B*K*Y*s^2 - B*M*Y*c^2*i2 + B*M*Y*i2*s^2 - B*N*Y*c^2*i1 + B*N*Y*i1*s^2 - B*Y*c^2*i2 + B*Y*c^2 + B*Y*i2*s^2 - B*Y*s^2 + N*c*i1*s)) * h3 +
      (-B^2*X*Y^2*c ^ k*(K + 1)*(K + 2)*(M*i2 + N*i1 + i2 - 1)) * hsc'

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.Holds .real :=
  rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos
    Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction.Holds .complex :=
  rubi04_01_12Rule050XPowerTimesPowerOfCosOfBinomialReduction_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin
    Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **4.1.12 #43** with `m = 2 n - 1`, `p > 1` and `b n p ≠ 0`: the reduction of
`x^m sin(a + b xⁿ)^p`. -/
theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.body rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.result rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "b" * env "n" * env "p" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW1' := hW1
  simp only [ne_eq, mul_eq_zero, not_or] at hW1'
  obtain ⟨⟨hb, hn⟩, hp0⟩ := hW1'
  have hmeq : env "m" + -1 * 2 * env "n" + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    push_cast at h
    linear_combination h
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : 1 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hkj : k = 2 * j - 1 := by
    have h1 : I.toInt? (env "m") = some (2 * j - 1) :=
      (I.toInt?_eq _ _).2 (by push_cast; rw [← h_n]; linear_combination hmeq)
    rw [hk_m] at h1
    exact Option.some.inj h1
  have hj0 : j ≠ 0 := by
    intro h; apply hn; rw [h_n, h]; simp
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hq0, hq2] at hw ⊢
    first | exact hw | exact ⟨hw.1, hw.2.1⟩ | exact ⟨hw.1, hw.2⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hq0, hq1, hb, hn, hp0] at hw ⊢
    first | exact hw.2 | exact ⟨hw.2, hw.2⟩ | exact ⟨hw.2, hw.2, hw.2⟩ | (trace_state; sorry)
  · simp only [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hD0 := hF.self_of_nhds
    simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, hq0] at hD0
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (by first | exact hD0.2 h | exact hD0 h | (trace_state; sorry))
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.body = t ^ k * I.sin (env "a" + env "b" * t ^ j) ^ q := by
      simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set P := (env "p")⁻¹ with hP_def
    have hU2 : env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2 * W2 = 1 := by
      rw [hW2_def]; exact mul_inv_cancel₀ (by simp [hb, hn, hp0])
    have hU1 : env "b" * env "n" * env "p" * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hUp : env "p" * P = 1 := by rw [hP_def]; exact mul_inv_cancel₀ hp0
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.result) =
        fun w => env "n" * I.sin (env "a" + env "b" * w ^ j) ^ q * W2 + -1 * w ^ j * I.cos (env "a" + env "b" * w ^ j) * I.sin (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * P * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hW2_def, hW1_def, hP_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    have hMd := HasDerivAt.comp t (hs _) hin
    have hNd := HasDerivAt.comp t (hcs _) hin
    have hX := hasDerivAt_zpow j t hx
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((hMq.const_mul (env "n")).mul_const W2).add ((((hX.const_mul (-1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul ((env "p" + -1) * P))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply]
    have hTk : t ^ k = t ^ j * t ^ (j - 1) := by
      rw [hkj, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring
    have hM0 : I.sin (env "a" + env "b" * t ^ j) ^ q = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : I.sin (env "a" + env "b" * t ^ j) ^ (q - 1) = I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) * I.sin (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hTk, hM0, hM1]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.sin (env "a" + env "b" * t ^ j) ^ (q - 2) = R
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (j - 1) = T1
    generalize t ^ j = Tn
    clear_value W2 W1 P
    simp only [h_n, h_p] at hU2 hU1 hUp ⊢
    push_cast
    linear_combination (S * C * R * T1 * (j : 𝕜) * W1) * hU2 + (-C ^ 2 * R * T1 * Tn - S * C * R * T1 * env "b" * (j : 𝕜) ^ 2 * (q : 𝕜) * W2 + R * T1 * Tn * P) * hU1 + (R * T1 * Tn - R * T1 * Tn * env "b" * (j : 𝕜) * W1) * hUp + (R * T1 * Tn * (W1 * env "b" * (j : 𝕜) - 1)) * hpt

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.Holds .real :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.Holds .complex :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

/-- **4.1.12 #44** with `m = 2 n - 1`, `p > 1` and `b n p ≠ 0`: the reduction of
`x^m cos(a + b xⁿ)^p`. -/
theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r)
    (hs : ∀ u : 𝕜, HasDerivAt I.sin (I.cos u) u) (hcs : ∀ u : 𝕜, HasDerivAt I.cos (-I.sin u) u)
    (hp : ∀ u : 𝕜, I.sin u ^ 2 + I.cos u ^ 2 = 1) :
    ReductionHolds I "x" rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.conditions rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.body rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.result rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have hW1 : env "b" * env "n" * env "p" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW1' := hW1
  simp only [ne_eq, mul_eq_zero, not_or] at hW1'
  obtain ⟨⟨hb, hn⟩, hp0⟩ := hW1'
  have hmeq : env "m" + -1 * 2 * env "n" + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    push_cast at h
    linear_combination h
  have hg := hc (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
  rcases hk_p : I.toInt? (env "p") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p] at h
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have h_p : env "p" = (q : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  have hq : 1 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : I.lt ((((1 : ℤ)) : ℚ) : 𝕜) ((q : ℚ) : 𝕜) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (hlt _ _).1 h'
  have hkj : k = 2 * j - 1 := by
    have h1 : I.toInt? (env "m") = some (2 * j - 1) :=
      (I.toInt?_eq _ _).2 (by push_cast; rw [← h_n]; linear_combination hmeq)
    rw [hk_m] at h1
    exact Option.some.inj h1
  have hj0 : j ≠ 0 := by
    intro h; apply hn; rw [h_n, h]; simp
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have hq2 : ¬ q - 2 < 0 := by omega
  have e1 : I.toInt? (env "p" + -1 * 1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e1' : I.toInt? (env "p" + -1) = some (q - 1) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2 : I.toInt? (env "p" + -1 * 2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : I.toInt? (env "p" + -2) = some (q - 2) := (I.toInt?_eq _ _).2 (by rw [h_p]; push_cast; ring)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hq0, hq2] at hw ⊢
    first | exact hw | exact ⟨hw.1, hw.2.1⟩ | exact ⟨hw.1, hw.2⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hq0, hq1, hb, hn, hp0] at hw ⊢
    first | exact hw.2 | exact ⟨hw.2, hw.2⟩ | exact ⟨hw.2, hw.2, hw.2⟩ | (trace_state; sorry)
  · simp only [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hD0 := hF.self_of_nhds
    simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, hq0] at hD0
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (by first | exact hD0.2 h | exact hD0 h | (trace_state; sorry))
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ (q - 2)) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, e2, e2']
    have hEF : eval I (Function.update env "x" t) rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.body = t ^ k * I.cos (env "a" + env "b" * t ^ j) ^ q := by
      simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, eval, hk_m, hk_n, hk_p]
    set W2 := (env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2)⁻¹ with hW2_def
    set W1 := (env "b" * env "n" * env "p")⁻¹ with hW1_def
    set P := (env "p")⁻¹ with hP_def
    have hU2 : env "b" ^ 2 * env "n" ^ 2 * env "p" ^ 2 * W2 = 1 := by
      rw [hW2_def]; exact mul_inv_cancel₀ (by simp [hb, hn, hp0])
    have hU1 : env "b" * env "n" * env "p" * W1 = 1 := by rw [hW1_def]; exact mul_inv_cancel₀ hW1
    have hUp : env "p" * P = 1 := by rw [hP_def]; exact mul_inv_cancel₀ hp0
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.result) =
        fun w => env "n" * I.cos (env "a" + env "b" * w ^ j) ^ q * W2 + 1 * w ^ j * I.sin (env "a" + env "b" * w ^ j) * I.cos (env "a" + env "b" * w ^ j) ^ (q - 1) * W1 + (env "p" + -1) * P * Φ "I1" w := by
      funext w
      simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e1, e1', Toolkit.toInt_neg_one, Toolkit.toInt_two, hW2_def, hW1_def, hP_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hin : HasDerivAt (fun w => (env "a" + env "b" * w ^ j)) (env "b" * ((j : 𝕜) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "b")).const_add (env "a")
    have hMd := HasDerivAt.comp t (hcs _) hin
    have hNd := HasDerivAt.comp t (hs _) hin
    have hX := hasDerivAt_zpow j t hx
    have hMq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hMd
    have hMq1 := HasDerivAt.comp t (hasDerivAt_zpow (q - 1) _ (Or.inr (by omega))) hMd
    refine ((((hMq.const_mul (env "n")).mul_const W2).add ((((hX.const_mul (1)).mul hNd).mul hMq1).mul_const W1)).add
      (hΦ'.const_mul ((env "p" + -1) * P))).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply]
    have hTk : t ^ k = t ^ j * t ^ (j - 1) := by
      rw [hkj, ← zpow_add' (Or.inr (Or.inl (by omega)))]; congr 1; ring
    have hM0 : I.cos (env "a" + env "b" * t ^ j) ^ q = I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) * I.cos (env "a" + env "b" * t ^ j) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), ← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    have hM1 : I.cos (env "a" + env "b" * t ^ j) ^ (q - 1) = I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) * I.cos (env "a" + env "b" * t ^ j) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega))]; congr 1; ring
    rw [show q - 1 - 1 = q - 2 by ring, hTk, hM0, hM1]
    have hpt := hp (env "a" + env "b" * t ^ j)
    generalize I.cos (env "a" + env "b" * t ^ j) ^ (q - 2) = R
    generalize I.sin (env "a" + env "b" * t ^ j) = S at hpt ⊢
    generalize I.cos (env "a" + env "b" * t ^ j) = C at hpt ⊢
    generalize t ^ (j - 1) = T1
    generalize t ^ j = Tn
    clear_value W2 W1 P
    simp only [h_n, h_p] at hU2 hU1 hUp ⊢
    push_cast
    linear_combination (-C * S * R * T1 * (j : 𝕜) * W1) * hU2 + (-S ^ 2 * R * T1 * Tn + C * S * R * T1 * env "b" * (j : 𝕜) ^ 2 * (q : 𝕜) * W2 + R * T1 * Tn * P) * hU1 + (R * T1 * Tn - R * T1 * Tn * env "b" * (j : 𝕜) * W1) * hUp + (R * T1 * Tn * (W1 * env "b" * (j : 𝕜) - 1)) * hpt

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.Holds .real :=
  rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.Holds .complex :=
  rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.12 #33: rewriting as another integral. -/
theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.conditions
      rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.body rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.result
      rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n) + 1) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hme1 : P.powDefined e (n + (-1)) := K.defined_of_eq_add_int (-1) hme (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n) + 1) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ * (e * t) := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp2 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow e (n + (-1)) = P.pow e n / e ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hme0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hme0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hb1 hb2 hbi hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (e * t) (m + (-n) + 1) = W1 at *
  have hsc1 := fc.sq (c + d * P.pow t n)
  generalize I.sin (c + d * P.pow t n) = sn1 at *
  generalize I.cos (c + d * P.pow t n) = cs1 at *
  generalize P.pow (e * t) (m + (-n)) = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  generalize P.pow e n = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_real : rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_complex : rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 4.1.12 #34: rewriting as another integral. -/
theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.conditions
      rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.body rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.result
      rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hi1, ho1, ho2, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n) + 1) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hme1 : P.powDefined e (n + (-1)) := K.defined_of_eq_add_int (-1) hme (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => c + d * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n) + 1) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ * (e * t) := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp2 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp3 : P.pow e (n + (-1)) = P.pow e n / e ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hme0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hme0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hb1 hb2 hbi hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (e * t) (m + (-n) + 1) = W1 at *
  have hsc1 := fc.sq (c + d * P.pow t n)
  generalize I.sin (c + d * P.pow t n) = sn1 at *
  generalize I.cos (c + d * P.pow t n) = cs1 at *
  generalize P.pow (e * t) (m + (-n)) = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow (e * t) m = W4 at *
  generalize P.pow e n = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  field_simp
  grind

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_real : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_complex : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 4.1.12 #43: lowering `p` by 2. -/
theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.conditions
      rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.body rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.result
      rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_complex : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.12 #44: lowering `p` by 2. -/
theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.conditions
      rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.body rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.result
      rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).const_mul _).mul_const _).fun_add
    ((((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n))
    hd2.self_of_nhds (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t m = (P.pow t n) ^ 2 * (t)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (-1) m hb2.self_of_nhds hb2.self_of_nhds
      (by push_cast; linear_combination (1) * he1)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  have hsc3 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t n = W4 at *
  generalize P.pow t m = W5 at *
  field_simp
  grind

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_real : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_complex : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.12 #45: splitting into two integrals. -/
theorem rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.conditions
      rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.body rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.result
      rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hi1, ho1, hi2, ho2, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add (((((K.hasDerivAt_comp_div (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n)
    (fc.cos _) (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.sin (a + b * P.pow v n)) hd5.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.sin _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = P.pow (I.sin (a + b * P.pow t n)) p /
    (I.sin (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.sin (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_real : rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_complex : rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.12 #46: splitting into two integrals. -/
theorem rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.conditions
      rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.body rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.result
      rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hi1, ho1, hi2, ho2, ⟨⟨hn1, hn2⟩, hn3⟩, ⟨hn4, hn5⟩, hn6⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-2)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n))) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) h h2
      (by push_cast; ring)).1
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-(2 * n)) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) h h2
      (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-n) + 1) :=
    (hb1.and hb2).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) h h2
      (by push_cast; ring)).1
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (a + b * P.pow x n)) (p + (-1)) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _).fun_add ((((K.hasDerivAt_comp_div (f := fun v => v)
    hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n)
    (fc.sin _) (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (a + b * P.pow v n)) hd5.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n) (fc.cos _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)))).mul_const _)).fun_add (h1.const_mul _)).fun_add
    (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hp2 : P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = P.pow (I.cos (a + b * P.pow t n)) p /
    (I.cos (a + b * P.pow t n)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb30 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb30)).symm
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hb2w := al.ne_zero _ _ hb2.self_of_nhds
  have hp3 : P.pow t (m + (-(2 * n)) + 1) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (1) (m + (-(2 * n)) + 1) hb1.self_of_nhds
      hb2.self_of_nhds (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  have hp4 : P.pow t (m + (-(2 * n))) = P.pow t m * ((P.pow t n) ^ 2)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-2) (0) (m + (-(2 * n))) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp5 : P.pow t (m + (-n) + 1) = P.pow t m * (P.pow t n)⁻¹ * t := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (1) (m + (-n) + 1) hb1.self_of_nhds hb2.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, pow_one]
  simp only [hp1, hp2, hp3, hp4, hp5]
  clear hb1 hb2 hb3 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2 hp3 hp4 hp5
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) (p + (-2)) = W2 at *
  generalize P.pow (I.cos (a + b * P.pow t n)) p = W3 at *
  generalize P.pow t (m + (-(2 * n)) + 1) = W4 at *
  have hsc4 := fc.sq (a + b * P.pow t n)
  generalize I.sin (a + b * P.pow t n) = sn1 at *
  generalize I.cos (a + b * P.pow t n) = cs1 at *
  generalize P.pow t (m + (-(2 * n))) = W5 at *
  generalize P.pow t (m + (-n) + 1) = W6 at *
  generalize P.pow t m = W7 at *
  generalize P.pow t n = W8 at *
  field_simp
  grind

theorem rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_real : rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_complex : rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.12 #31: rewriting as another integral. -/
theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.conditions
      rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.body rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.result
      rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.integrals rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (n * 2⁻¹) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v (n * 2⁻¹)) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hd1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hal1 : P.pow t n = P.pow t (n * 2⁻¹) ^ 2 := by
    have h := (al.mul_int t (n * 2⁻¹) 2 hd1.self_of_nhds).2
    have e : n * 2⁻¹ * ((2 : ℤ) : 𝕜) = n := by
      push_cast
      field_simp
    rw [e] at h
    rw [h]
    exact zpow_ofNat _ _
  simp only [hal1]
  have hp1 : P.pow t (n * 2⁻¹) = P.pow t (n * 2⁻¹ + (-1)) * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  clear hb1 hb2 hd1 h1
  have hsc0 := fc.sq (a + b * (P.pow t (n * 2⁻¹)) ^ 2)
  generalize I.sin (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = sn1 at *
  generalize I.cos (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = cs1 at *
  generalize P.pow t (n * 2⁻¹ + (-1)) = W1 at *
  generalize P.pow t (n * 2⁻¹) = W2 at *
  simp only [hp1]
  field_simp

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_real : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_complex : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

/-- 4.1.12 #32: rewriting as another integral. -/
theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.conditions
      rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.body rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.result
      rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.integrals rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (n * 2⁻¹) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v (n * 2⁻¹)) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hd1.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hal1 : P.pow t n = P.pow t (n * 2⁻¹) ^ 2 := by
    have h := (al.mul_int t (n * 2⁻¹) 2 hd1.self_of_nhds).2
    have e : n * 2⁻¹ * ((2 : ℤ) : 𝕜) = n := by
      push_cast
      field_simp
    rw [e] at h
    rw [h]
    exact zpow_ofNat _ _
  simp only [hal1]
  have hp1 : P.pow t (n * 2⁻¹) = P.pow t (n * 2⁻¹ + (-1)) * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  clear hb1 hb2 hd1 h1
  have hsc0 := fc.sq (a + b * (P.pow t (n * 2⁻¹)) ^ 2)
  generalize I.sin (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = sn1 at *
  generalize I.cos (a + b * (P.pow t (n * 2⁻¹)) ^ 2) = cs1 at *
  generalize P.pow t (n * 2⁻¹ + (-1)) = W1 at *
  generalize P.pow t (n * 2⁻¹) = W2 at *
  simp only [hp1]
  field_simp

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_real : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_complex : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.x rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.body rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.result
      rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.integrals rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .real :=
  rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .complex :=
  rubi04_01_12Rule029XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.x rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.conditions rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.body rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.result
      rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.integrals rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .real :=
  rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .complex :=
  rubi04_01_12Rule030XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution_holds_complex_integer_exponents : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution, rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution_holds_complex : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution, rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution_holds_real : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution, rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution_holds_real_integer_exponents : rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitution, rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution_holds_complex_integer_exponents : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution, rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution_holds_complex : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution, rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution_holds_real : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution, rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution_holds_real_integer_exponents : rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitution, rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate]) (by simp)
    rubi04_01_12Rule034XPowerTimesCosOfBinomialSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction, rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction_holds_complex : rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction, rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction_holds_real : rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction, rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction, rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule035XPowerTimesSinOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule035XPowerTimesSinOfBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy_holds_complex_integer_exponents : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy_holds_complex : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy_holds_real : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy_holds_real_integer_exponents : rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.var "n")) (.int 0))]
    (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy, rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h1 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.app2 .add (.var "m") (.int 1)) (.var "n")) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule036XPowerTimesCosOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction_holds_complex : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction_holds_real : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction, rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule045XPowerTimesPowerOfSinOfBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction_holds_complex_integer_exponents : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction, rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction_holds_complex : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction, rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction_holds_real : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction, rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction_holds_real_integer_exponents : rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction, rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h1 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule046XPowerTimesPowerOfCosOfBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy_holds_complex_integer_exponents : rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy, rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy_holds_complex : rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy, rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy_holds_real : rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy, rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy_holds_real_integer_exponents : rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy, rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule047XPowerTimesPowerOfSinOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy_holds_complex_integer_exponents : rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy, rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy_holds_complex : rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy, rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy_holds_real : rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy, rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy_holds_real_integer_exponents : rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.int 0)), (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)), (.ne (.var "p") (.int 0))]
    (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy, rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "p") (.int 1)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h1 := h (.int (.var "n")) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h2 := h (.gt (.var "n") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h3 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_12Rule048XPowerTimesPowerOfCosOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

