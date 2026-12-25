module

public import OSR.Rubi.Chapter04.Section04_03_11.StatedRules001To024
public import OSR.Rubi.Chapter04.Section04_05_11.StatedRules001To018
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.Sine
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.11: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_conditions_imply_n_is_half_integer (env : String → ℝ) (gs : ∀ g ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions[0]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
  have gp := gs _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions[1]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
  norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_real_integer_exponents : rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions[0]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
  have gp := guards _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions[1]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
  norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals[0]! ∈ rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals by simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs "x" "I1" t)) rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs Φ "x" v) rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.body) t
      simpa [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_conditions_imply_n_is_half_integer (env : String → ℝ) (gs : ∀ g ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions[0]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
  have gp := gs _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions[1]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
  norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_real_integer_exponents : rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.Holds .real := by
  intro env guards t source
  have gi := guards _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions[0]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
  have gp := guards _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions[1]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
  norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_,k,hk⟩ := gi
  have atT := source.self_of_nhds
  have ha : ∃ a : ℤ, intValue? (env "n") = some a := by
    norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, Defined, eval, FieldInterpretation.real] at atT
    grind
  obtain ⟨j,hj⟩ := ha
  have unit := Toolkit.eq_one_of_int_of_inv_int hj hk (inv_pos.mpr gp.2)
  have center (z:ℝ) : substitutedValueAt FieldInterpretation.real env rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs "x" "I1" z = z := by
    norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution,substitutedValueAt,eval,FieldInterpretation.real,unit]
  constructor
  · intro i hi
    simp only [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution,List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      intro g eq
      change some (.pow (.var "x") (.var "n") : Expr) = some g at eq
      simp only [Option.some.injEq] at eq
      subst g
      change Defined FieldInterpretation.real (Function.update env "x" v) (.pow (.var "x") (.var "n"))
      norm_num [Defined,eval,FieldInterpretation.real,unit]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs "x" "I1" t), Defined .real (Function.update env "x" u) rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals[0]!.2
      rw [center]
      filter_upwards [source] with v hv
      simpa [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, Defined,eval,FieldInterpretation.real,unit] using hv
  · intro Φ slope
    have d := slope _ (show rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals[0]! ∈ rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals by simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval .real (Function.update env "x" (substitutedValueAt .real env rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs "x" "I1" t)) rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals[0]!.2) (substitutedValueAt .real env rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs "x" "I1" t) at d
    rw [center] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined,eval,FieldInterpretation.real,unit]
    · change HasDerivAt (fun v => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs Φ "x" v) rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.result) (eval .real (Function.update env "x" t) rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.body) t
      simpa [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,unit] using d

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution_conditions_imply_n_is_half_integer (env : String → ℝ) (gs : ∀ g ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions[0]! ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution])
  have gp := gs _ (show rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions[1]! ∈ rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution])
  norm_num [rubi04_05_11Rule001PowerOfLinearInSecOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

/-- The reciprocal is an actual positive integer under the source guards. -/
theorem rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution_conditions_imply_n_is_half_integer (env : String → ℝ) (gs : ∀ g ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions, g.Holds .real env) :
    ∃ k : ℤ, 0 < k ∧ env "n" = ((k:ℝ))⁻¹ := by
  have gi := gs _ (show rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions[0]! ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution])
  have gp := gs _ (show rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions[1]! ∈ rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution.conditions by simp [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution])
  norm_num [rubi04_05_11Rule002PowerOfLinearInCscOfBinomialSubstitution, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨_, k,hk⟩ := gi
  have eq := (intValue?_eq_some_iff _ _).1 hk
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (show (0:ℝ)<k by rw [←eq];exact inv_pos.mpr gp.2)
  · rw [←eq, inv_inv]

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .tan (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "p", "m", "n", "q"]
  conditions := [.int (.var "n"),
    .ge (.var "m") (.var "n"),
    .eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
  priority := 18025
  description := "RUBI 4.3.11 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:19" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#19"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.body (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? (((((m:ℝ) + (-1*(n:ℝ))) + 1) + -1) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((m:ℝ) + (-1*(n:ℝ))) + 1) : ℝ) = some (m - n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*(n:ℝ))) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard1 := hcs (rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : n ≤ m := by nextBound guard1
  have guard2 := hcs (rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.conditions[3]!) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate])
  norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard2 : (q : ℤ) = 1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have nonzeroN : n ≠ 0 := by grind
  have domN : n < 0 → t ≠ 0 := by grind -ring
  have leMN : n ≤ m := by omega
  have liftMN : t^(m + -n + 1) = t^(m + -n)*t := by
    simpa only [pow_one, Nat.cast_one] using zpow_add_int t (m + -n) 1 (Or.inr (by omega))
  have joinMN : t^m = t^(m + -n) * t^(n + -1) * t := by
    by_cases ht : t=0
    · have hnn : ¬n<0 := fun hh => domN hh ht
      have hnpos : 0 < n := by omega
      have hmpos : m ≠ 0 := by omega
      simp [ht,zero_zpow _ hmpos]
    · rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
  generalize (env "a" + (env "b" * (t^n))) = Z at *
  simp only [intGuard2, zpow_one]
  have dom1 : (RealFunctions.sec Z) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power1_1 : (RealFunctions.sec Z)^p = (RealFunctions.sec Z)^(p + (-1)) * (RealFunctions.sec Z)^1 := by
    exact (congrArg (fun exponent : ℤ => (RealFunctions.sec Z)^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (RealFunctions.sec Z) (p + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (RealFunctions.sec Z)^(p + (-1)) = W1
  simp only [liftMN,joinMN]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq Z
  generalize Real.sin Z = S at *
  generalize Real.cos Z = C at *
  field_simp [*]
  grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:20"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app1 .cot (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "q")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))))]
  independent := ["a", "b", "p", "m", "n", "q"]
  conditions := [.int (.var "n"),
    .ge (.var "m") (.var "n"),
    .eq (.var "q") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
  priority := 18046
  description := "RUBI 4.3.11 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p:20" "4 Trig functions/4.3 Tangent/4.3.11 (e x)^m (a+b tan(c+d x^n))^p.m#20"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_real_integer_exponents : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hp] at h
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | q
  · have h := hF.self_of_nhds
    simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, FieldInterpretation.real, Defined, eval, hq] at h
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have idx0 : intValue? (((((m:ℝ) + (-1*(n:ℝ))) + 1) + -1) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? ((((m:ℝ) + (-1*(n:ℝ))) + 1) : ℝ) = some (m - n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((m:ℝ) + (-1*(n:ℝ))) : ℝ) = some (m - n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? (((n:ℝ) + -1) : ℝ) = some (n - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? (((p:ℝ) + -1) : ℝ) = some (p - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? ((p:ℝ) : ℝ) = some (p) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? ((q:ℝ) : ℝ) = some (q) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx12 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx13 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx14 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx15 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13 idx14 idx15
  have guard1 := hcs (rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.conditions[1]!) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate])
  norm_num [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard1
  have bound1 : n ≤ m := by nextBound guard1
  have guard2 := hcs (rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.conditions[2]!) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate])
  norm_num [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard2
  have guard3 := hcs (rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.conditions[3]!) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate])
  norm_num [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at guard3
  have intGuard2 : (q : ℤ) = 1 := by exact_mod_cast guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, ep, eq, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13, idx14, idx15]
  all_goals try solve | grind -ring (splits := 5)
  have nonzeroN : n ≠ 0 := by grind
  have domN : n < 0 → t ≠ 0 := by grind -ring
  have leMN : n ≤ m := by omega
  have liftMN : t^(m + -n + 1) = t^(m + -n)*t := by
    simpa only [pow_one, Nat.cast_one] using zpow_add_int t (m + -n) 1 (Or.inr (by omega))
  have joinMN : t^m = t^(m + -n) * t^(n + -1) * t := by
    by_cases ht : t=0
    · have hnn : ¬n<0 := fun hh => domN hh ht
      have hnpos : 0 < n := by omega
      have hmpos : m ≠ 0 := by omega
      simp [ht,zero_zpow _ hmpos]
    · rw [← zpow_add₀ ht, ← zpow_add_one₀ ht]; congr 1; omega
  generalize (env "a" + (env "b" * (t^n))) = Z at *
  simp only [intGuard2, zpow_one]
  have dom1 : (RealFunctions.csc Z) ≠ 0 ∨ 0 ≤ (p + (-1)) := by nextDom
  have power1_1 : (RealFunctions.csc Z)^p = (RealFunctions.csc Z)^(p + (-1)) * (RealFunctions.csc Z)^1 := by
    exact (congrArg (fun exponent : ℤ => (RealFunctions.csc Z)^exponent)
      (show p = (p + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (RealFunctions.csc Z) (p + (-1)) 1 dom1)
  try simp only [power1_1]
  generalize (RealFunctions.csc Z)^(p + (-1)) = W1
  simp only [liftMN,joinMN]
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq Z
  generalize Real.sin Z = S at *
  generalize Real.cos Z = C at *
  field_simp [*]
  grobner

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
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.11 #3: rewriting as the same integral. -/
theorem rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.conditions
      rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.body rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.result
      rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_real : rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_complex : rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi04_03_11Rule003PowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.11 #13: rewriting as the same integral. -/
theorem rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.conditions
      rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.body rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.result
      rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_real : rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_complex : rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi04_03_11Rule017XPowerTimesPowerOfLinearInTanOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.11 #14: rewriting as the same integral. -/
theorem rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.conditions
      rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.body rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.result
      rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_real : rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_complex : rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi04_03_11Rule018XPowerTimesPowerOfLinearInCotOfBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy
  _root_.OSR.Rubi.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_03_11.real_pow_neg (u p : ℝ) (h : PowerExtension.real.powDefined u p) :
    PowerExtension.real.pow u p ≠ 0 ∧ PowerExtension.real.pow u (-p) = (PowerExtension.real.pow u p)⁻¹ ∧
      PowerExtension.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

theorem Section04_03_11.complex_pow_neg (u p : ℂ) (h : PowerExtension.complex.powDefined u p) :
    PowerExtension.complex.pow u p ≠ 0 ∧ PowerExtension.complex.pow u (-p) = (PowerExtension.complex.pow u p)⁻¹ ∧
      PowerExtension.complex.powDefined u (-p) := by
  have hu := PowerDerivativeLaws.complex.ne_zero _ _ h
  refine ⟨fun h0 => hu ((Complex.cpow_eq_zero_iff _ _).1 h0).1, Complex.cpow_neg _ _, ?_⟩
  exact h.elim Or.inl fun ⟨h1, k, hk⟩ => Or.inr ⟨h1, -k, by rw [hk]; push_cast; rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy
  _root_.OSR.Rubi.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem Section04_03_11.real_csc_defined_of_cot_defined (z : ℝ) (h : FieldInterpretation.real.fnDefined .cot z) :
    FieldInterpretation.real.fnDefined .csc z := h

theorem Section04_03_11.complex_csc_defined_of_cot_defined (z : ℂ) (h : FieldInterpretation.complex.fnDefined .cot z) :
    FieldInterpretation.complex.fnDefined .csc z := h

theorem Section04_03_11.real_pow_zpow_eq_self_of_mul_eq_one (u p : ℝ) (k : ℤ) (h : PowerExtension.real.powDefined u p) (hp : p * k = 1) :
    PowerExtension.real.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rcases h with h | ⟨h, j, rfl⟩
  · rw [← Real.rpow_intCast, ← Real.rpow_mul h.le, hp, Real.rpow_one]
  · rw [Real.rpow_intCast, ← zpow_mul, show j * k = 1 by exact_mod_cast hp, zpow_one]

theorem Section04_03_11.complex_pow_zpow_eq_self_of_mul_eq_one (u p : ℂ) (k : ℤ) (h : PowerExtension.complex.powDefined u p)
  (hp : p * k = 1) :
    PowerExtension.complex.pow u p ^ k = u := by
  change (u ^ p) ^ k = u
  rw [← Complex.cpow_mul_int, hp, Complex.cpow_one]

omit [CharZero 𝕜] in
/-- 4.3.11 #1: rewriting as another integral. -/
theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t)) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.conditions rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.body
      rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.result rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.integrals rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).1 (hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.defined_intCast_nhds_of_ne_zero hN _⟩, ho.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.1)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_pow_div hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_real : rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_11.real_pow_zpow_eq_self_of_mul_eq_one Section04_03_11.real_pow_neg Toolkit.real_trig_eventually_defined_and_continuousAt

theorem rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_complex : rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution.HoldsForAllExponents .complex :=
  rubi04_03_11Rule001PowerOfLinearInTanOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_11.complex_pow_zpow_eq_self_of_mul_eq_one Section04_03_11.complex_pow_neg
    Toolkit.complex_trig_eventually_defined_and_continuousAt

omit [CharZero 𝕜] in
/-- 4.3.11 #2: rewriting as another integral. -/
theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (pinv : ∀ u p (k : ℤ), P.powDefined u p → p * k = 1 → P.pow u p ^ k = u)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (opn : ∀ c d t,
      (I.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, I.tanDefined (c + d * x)) ∧
        ContinuousAt (fun x => I.tan (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .sec (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .sec (c + d * x)) t) ∧
      (I.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .csc (c + d * x)) t ∧
        (∀ᶠ x in 𝓝 t, I.fnDefined .cot (c + d * x)) ∧
        ContinuousAt (fun x => I.fn .cot (c + d * x)) t))
    (cotdf : ∀ z, I.fnDefined .cot z → I.fnDefined .csc z) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.conditions rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.body
      rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.result rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.integrals rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.substs := by
  intro env hcs t hF
  simp [rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hn, k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have hn0 : n ≠ 0 := hn.elim id (K.ne_zero _ _)
  have hN := (neg _ _ hb1.self_of_nhds).1
  have e1 : n⁻¹ + -1 = ((k - 1 : ℤ) : 𝕜) := by rw [hk]; push_cast; ring
  have e2 := pinv t n k hb1.self_of_nhds (by rw [← hk]; exact mul_inv_cancel₀ hn0)
  have hd := hb2.self_of_nhds
  have ho := (opn c d (P.pow t n)).2 (cotdf _ hd)
  refine ⟨⟨hb1, ⟨hn, e1 ▸ K.defined_intCast_nhds_of_ne_zero hN _⟩, ho.2.2.1,
    (continuousAt_const.add (continuousAt_const.mul ho.2.2.2)).eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)⟩, fun Φ h1 => ⟨hn, ?_⟩⟩
  refine ((h1.comp t (K.hasDerivAt_pow_div hb1.self_of_nhds)).const_mul _).congr_deriv ?_
  rw [e1, K.pow_int, zpow_sub_one₀ hN, e2]
  field_simp

theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_real : rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.HoldsForAllExponents .real :=
  rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_11.real_pow_zpow_eq_self_of_mul_eq_one Section04_03_11.real_pow_neg Toolkit.real_trig_eventually_defined_and_continuousAt Section04_03_11.real_csc_defined_of_cot_defined

theorem rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_complex : rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution.HoldsForAllExponents .complex :=
  rubi04_03_11Rule002PowerOfLinearInCotOfBinomialSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_11.complex_pow_zpow_eq_self_of_mul_eq_one Section04_03_11.complex_pow_neg
    Toolkit.complex_trig_eventually_defined_and_continuousAt Section04_03_11.complex_csc_defined_of_cot_defined

omit [CharZero 𝕜] in
/-- 4.3.11 #19: rewriting as another integral. -/
theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.conditions
      rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.body
      rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.result rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, rfl, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .sec (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.cos (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .sec (a + b * P.pow v k)) hb4.self_of_nhds hd)).mul_const _).add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ ht, K.pow_eq_pow_mul_zpow (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .sec (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_real : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined
    Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_complex : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_cot_eq_cos_mul_inv_sin

omit [CharZero 𝕜] in
/-- 4.3.11 #20: rewriting as another integral. -/
theorem rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cscne : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.conditions
      rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.body
      rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.result rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, rfl, ⟨hb, hn⟩, hp⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined x m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined x k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (a + b * P.pow x k) := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .csc (a + b * P.pow x k)) p := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + -k + 1) := hb5.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := K.ne_zero _ _ hb1.self_of_nhds
  have h40 := K.ne_zero _ _ hb4.self_of_nhds
  have h0 : I.sin (a + b * P.pow t k) ≠ 0 := fun h => h40 (by simp [tri.2.2.1, h])
  have hd := (Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 a b (P.pow t k) h0).comp t
    (K.hasDerivAt_pow_div hb2.self_of_nhds)
  refine ((((K.hasDerivAt_pow_div hb6.self_of_nhds).mul (K.hasDerivAt_comp_div
    (f := fun v => I.fn .csc (a + b * P.pow v k)) hb4.self_of_nhds hd)).mul_const _).neg.add
      (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ ht, K.pow_eq_pow_mul_zpow (p := m) (-k) ht (by push_cast; ring)]
  generalize P.pow (I.fn .csc (a + b * P.pow t k)) p = W
  have h3 := zpow_ne_zero k ht
  simp only [K.pow_int, K.pow_one, tri.1, tri.2.1, tri.2.2.1, cot, zpow_neg] at *
  generalize t ^ k = T at *
  generalize hz : a + b * T = z at *
  field_simp
  ring

theorem rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_real : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined
    Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_complex : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined Toolkit.complex_cot_eq_cos_mul_inv_sin

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_03_11Rule004PowerOfLinearInCotOfBinomialUnevaluated_holds_real : rubi04_03_11Rule004PowerOfLinearInCotOfBinomialUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_03_11Rule004PowerOfLinearInCotOfBinomialUnevaluated_holds_complex : rubi04_03_11Rule004PowerOfLinearInCotOfBinomialUnevaluated.HoldsForAllExponents .complex :=
  reductionHoldsForAllExponents_self (by decide)

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_11Rule005PowerOfLinearInTanOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_11Rule005PowerOfLinearInTanOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_11Rule005PowerOfLinearInTanOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_11Rule005PowerOfLinearInTanOfBinomialInLinearSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_11Rule006PowerOfLinearInCotOfBinomialInLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_11Rule006PowerOfLinearInCotOfBinomialInLinearSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi04_03_11Rule006PowerOfLinearInCotOfBinomialInLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_11Rule006PowerOfLinearInCotOfBinomialInLinearSubstitution .complex :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.x rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.conditions rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.body rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.result
      rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.integrals rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution .real :=
  rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution .complex :=
  rubi04_03_11Rule009XPowerTimesPowerOfLinearInTanOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.x rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.conditions rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.body rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.result
      rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.integrals rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution))))) (.var rfl) (by decide))

theorem rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution .real :=
  rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution .complex :=
  rubi04_03_11Rule010XPowerTimesPowerOfLinearInCotOfBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.conditions rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.body
        rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.result rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.tan (c + d * X2) = X3 at *
  field_simp
  ring

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_real : rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.HoldsForAllExponents .real :=
    rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_complex : rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy.HoldsForAllExponents .complex :=
    rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReductionListCopy_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.conditions rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.body rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.result rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.tan (c + d * X2) = X3 at *
  field_simp
  ring

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_real : rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.HoldsForAllExponents .real := rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_complex : rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction.HoldsForAllExponents .complex := rubi04_03_11Rule011XPowerTimesSquareOfTanOfBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.conditions rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.body rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.result rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, H5, H6⟩ := hF
  have hp1 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1) (r := P.pow x m * (P.pow x n)⁻¹ * x) 1
      (-1) 1 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + 1 + -1) (r := P.pow x m * (P.pow x n)⁻¹) 1
      (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H5
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨H4, hp4.1, H5, H6⟩, ⟨⟨⟨⟨hp1.1, H5, H6⟩, mul_ne_zero (H2) (H3)⟩, mul_ne_zero (H2) (H3)⟩,
      fun _ => FunctionHasDerivativeAt.cot L.fn H6 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.fn .cot (c + d * X2) = X3 at *
  field_simp
  ring

theorem rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_real : rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.HoldsForAllExponents .real := rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_complex : rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction.HoldsForAllExponents .complex := rubi04_03_11Rule012XPowerTimesSquareOfCotOfBinomialReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy_holds_complex : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy, rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy_holds_real : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy, rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy_holds_real_integer_exponents : rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy, rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_11Rule023XPowerTimesPowerOfSecOfBinomialTimesTanOfBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction_holds_complex : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction, rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction_holds_real : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction, rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction_holds_real_integer_exponents : rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0))]
    (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction, rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.int (.var "n")) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h1 := h (.ge (.var "m") (.var "n")) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_11Rule024XPowerTimesPowerOfCscOfBinomialTimesCotOfBinomialReductionNondegenerate_holds_real_integer_exponents
