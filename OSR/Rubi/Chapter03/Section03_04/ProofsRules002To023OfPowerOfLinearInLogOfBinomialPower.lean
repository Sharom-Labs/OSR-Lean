module

public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.Provenance
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Rubi.Chapter03.Section03.Lemmas
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section03_04.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

/-- rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy with NeQ[Multiply[f, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[n, 0] -/
def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "p"))))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9321
  description := "rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopy with NeQ[Multiply[f, Add[m, 1]], 0]; NeQ[p, 0]; NeQ[n, 0]"
  provenance := Section03_04.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:7" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#7"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate` over ℝ in the extension. -/
theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate_holds_real_with_heads_aux (P : FractionalPower.PowerExtension FieldInterpretation.real) (K : FractionalPower.PowerDerivativeLaws FieldInterpretation.real P) :
    FractionalPower.ReductionHoldsForAllExponents FieldInterpretation.real P "x" rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.conditions rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body
      rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.result rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [FieldInterpretation.real] at *
  obtain ⟨-, ⟨hf, hm1⟩, -, -⟩ := hcs
  obtain ⟨hE, ⟨hX, hA⟩, hL⟩ := hF
  have hE0 := hE.self_of_nhds; have hX0 := hX.self_of_nhds; have hA0 := hA.self_of_nhds
  have hL0 := hL.self_of_nhds
  have hT := K.ne_zero _ _ hX0; have hAn := K.ne_zero _ _ hA0
  refine ⟨⟨⟨hX.mono fun v hv => K.defined_add_neg_one hv, hE.mono fun v hv => K.defined_add_one hv⟩,
    hX, hA.mono fun v hv => Or.inl (K.ne_zero _ _ hv)⟩,
    fun Φ h1 => ⟨⟨⟨hE.mono fun v hv => K.defined_add_one hv, ⟨hX, hA⟩, hL⟩, Or.inl ⟨hf, hm1⟩⟩, ?_⟩⟩
  have hi := K.mul_pow_neg_one (mul_ne_zero hf hm1)
  have hP1 := K.hasDerivAt_const_mul_pow_sub_one (c := f) (K.defined_add_one hE0)
  have hB := K.hasDerivAt_binomial_pow_sub_one hX0 hA0
  have hLg := (hB.const_mul c).log hL0.ne'
  convert (((hP1.mul ((hLg.const_mul b).const_add a)).mul_const (P.pow (f * (m + 1)) (-1))).add
    ((h1.const_mul (b * e * n * p * P.pow (f * (m + 1)) (-1))).neg)) using 1
  generalize P.pow (f * (m + 1)) (-1) = D at hi ⊢
  simp only [add_sub_cancel_right]
  generalize Real.log (c * P.pow (d + e * P.pow t n) p) = Lg
  rw [K.pow_add_one m (K.ne_zero _ _ hE0), K.pow_eq_sub_one_mul p hAn, K.pow_neg_one,
    show n + -1 = n - 1 by ring]
  have hcZ : c * P.pow (d + e * P.pow t n) (p - 1) ≠ 0 := by
    rw [K.pow_eq_sub_one_mul p hAn, ← mul_assoc] at hL0; exact left_ne_zero_of_mul hL0.ne'
  have hc : c ≠ 0 := left_ne_zero_of_mul hcZ
  have hZ := right_ne_zero_of_mul hcZ
  generalize P.pow (d + e * P.pow t n) (p - 1) = Z at hZ ⊢
  have hfrac : c * (p * Z * (e * (n * P.pow t (n - 1)))) / (c * (Z * (d + e * P.pow t n))) =
      p * e * n * P.pow t (n - 1) * (d + e * P.pow t n)⁻¹ := by
    field_simp
  rw [hfrac]
  generalize P.pow (f * t) m = U, P.pow t (n - 1) = Y, (d + e * P.pow t n) = A at *
  linear_combination (-(U * (a + b * Lg))) * hi

theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate_holds_real : rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate_holds_real_with_heads_aux FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="e" ∨ s="c" ∨ s="p" ∨ s="n" ∨ s="f" ∨ s="b" then 1 else 0

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate rfl rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def Section03_04.powerLogBinomialNondegenerateRestricted := Toolkit.ruleWithExtraConditions rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate "_constant_log_term" Toolkit.conditionEOrBIsZero

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simpl" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simpl [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- `rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerateConstantLogCase`, stated through its shared definition. -/
def rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { Section03_04.powerLogBinomialNondegenerateRestricted with id := "integration.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerateConstantLogCase" }

theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show Section03_04.powerLogBinomialNondegenerateRestricted.Holds .complex
  show ReductionHolds FieldInterpretation.complex "x" Section03_04.powerLogBinomialNondegenerateRestricted.conditions rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.result rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.integrals
  intro env gs t source
  have guard : Toolkit.AllConditionsHoldComplex env Toolkit.conditionEOrBIsZero := Toolkit.extra_conditions_hold_of_restricted_rule gs
  have old : Toolkit.AllConditionsHoldComplex env rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.conditions := fun c hc => gs c (List.mem_append_left _ hc)
  rcases hm : intValue? (env "m") with _ | jm
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm] at hh
  have cm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | jn
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn] at hh
  have cn := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | jp
  · have hh := source.self_of_nhds
    simpl [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,hp] at hh
  have cp := (intValue?_eq_some_iff _ _).1 hp
  have nextm : intValue? (env "m"+1) = some (jm+1) := (intValue?_eq_some_iff _ _).2 (by rw [cm]; push_cast; ring)
  have nextn : intValue? (env "n"+ -1) = some (jn-1) := (intValue?_eq_some_iff _ _).2 (by rw [cn]; push_cast; ring)
  have ng := old (.ne (.var "p") (.int 0)) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate])
  simpl [Condition.Holds,Defined,eval] at ng
  have nn : jp ≠ 0 := by intro h; apply ng; rw [cp,h]; simp
  have denom (x : ℂ) (hx : Defined FieldInterpretation.complex (Function.update env "x" x) rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body) : env "d" + env "e" * x ^ jn ≠ 0 := by
    intro zz
    simpl [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,hp,nextm,nextn,zz,zero_zpow jp nn] at hx
  have nj : jn ≠ 0 := by
    have g := old (.ne (.var "n") (.int 0)) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate]); simpl [Condition.Holds,Defined,eval] at g
    intro n0; exact g (by rw [cn,n0]; simp)
  have g1 := old _ (show rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.conditions[1]! ∈ rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.conditions by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate])
  simpl [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,Condition.Holds,Defined,eval] at g1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    all_goals
      filter_upwards [source] with v hv
      have dd := denom v hv
      simpl [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,hp,nextm,nextn,dd] at hv ⊢
      all_goals grind
  · filter_upwards [source] with v hv
    have dd := denom v hv
    simpl [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,hp,nextm,nextn,assignmentWithIntegralValues,dd,g1] at hv ⊢
    all_goals grind
  · have cases := guard (.or (Toolkit.conditionVariableIsZero "e") (Toolkit.conditionVariableIsZero "b")) (by simp [Toolkit.conditionEOrBIsZero])
    simpl [Toolkit.conditionVariableIsZero,Condition.Holds,Defined,eval] at cases
    have ht := source.self_of_nhds
    have baseOK : env "f"*t ≠ 0 ∨ 0 ≤ jm+1 := by
      simpl [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,Defined,eval,FieldInterpretation.complex,hm,hn,hp,nextm,nextn] at ht
      by_cases neg : jm+1 < 0
      · left; apply mul_ne_zero g1.1; grind
      · right; omega
    have hmk : (jm:ℂ)+1 ≠ 0 := by simpa [cm] using g1.2
    rcases cases with he|hb
    · have H := Section03.hasDerivAt_const_mul_zpow_succ_div (env "f") t (env "a"+env "b"*Complex.log (env "c"*(env "d")^jp)) jm g1.1 hmk baseOK
      rw [← cm] at H
      simpa [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hm,hn,hp,nextm,nextn,assignmentWithIntegralValues,he] using H
    · have H := Section03.hasDerivAt_const_mul_zpow_succ_div (env "f") t (env "a") jm g1.1 hmk baseOK
      rw [← cm] at H
      simpa [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,hm,hn,hp,nextm,nextn,assignmentWithIntegralValues,hb] using H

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.conditions rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.result rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hA0 := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hp0 : env "p" ≠ 0 := by have h := hc (.ne (.var "p") (.int 0)) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hn0 : env "n" ≠ 0 := by have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_n : intValue? (env "n") with _ | jn
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (jn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | jp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (jp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have en1 : intValue? (env "n" + -1 * 1) = some (jn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have en1' : intValue? (env "n" + -1) = some (jn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have hjp0 : jp ≠ 0 := by intro h; apply hp0; rw [h_p, h]; simp
  have hjn0 : jn ≠ 0 := by intro h; apply hn0; rw [h_n, h]; simp
  have hEne : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w ^ jn) ^ jp → (env "d" + env "e" * w ^ jn) ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow jp hjp0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body →
      (k < 0 → env "f" ≠ 0 ∧ w ≠ 0) ∧ 0 < env "c" * (env "d" + env "e" * w ^ jn) ^ jp ∧ (jn < 0 → w ≠ 0) := by
    intro w h
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero] at h
    first | tauto | (trace_state; sorry)
  have hw0 : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body → (jn - 1 < 0 → w ≠ 0) := by
    intro w hw h
    obtain ⟨_, _, h3⟩ := hBody w hw
    exact h3 (by omega)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    have h4 := hw0 w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero, hEne w h2]
    exact ⟨⟨fun h => h4 (by omega), fun h => h1 (by omega)⟩, h3⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hBody w hw
    simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero, h2, hA0, hEne w h2]
    exact ⟨fun h => (h1 (by omega)).2, h3⟩
  · simp only [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨h1, hp2', h3⟩ := hBody t hF.self_of_nhds
    have hE0 := hEne t hp2'
    have hft : env "f" * t ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (h1 h).1 (h1 h).2)
      · exact Or.inr (by omega)
    have hft1 : env "f" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hft with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have htn : t ≠ 0 ∨ 0 ≤ jn := by
      by_cases h : jn < 0
      · exact Or.inl (h3 h)
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") (t ^ (jn - 1) * (env "f" * t) ^ (k + 1) * (env "d" + env "e" * t ^ jn)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body = (env "f" * t) ^ k * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t ^ jn) ^ jp)) := by
      simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w ^ jn) ^ jp)) * (env "f" * (env "m" + 1))⁻¹ + -1 * env "b" * env "e" * env "n" * env "p" * (env "f" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_n, hk_p, em1, en1, en1', hm1, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hlin : HasDerivAt (fun w => env "f" * w) (env "f") t := by
      simpa using (hasDerivAt_id t).const_mul (env "f")
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hft1) hlin
    have hEd : HasDerivAt (fun w => (env "d" + env "e" * w ^ jn)) (env "e" * ((jn : ℝ) * t ^ (jn - 1))) t :=
      ((hasDerivAt_zpow jn t htn).const_mul _).const_add _
    have hL2 := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t ^ jn) jp hp2').comp t hEd
    have hΛ := (hL2.const_mul (env "b")).const_add (env "a")
    refine (((hFp.mul hΛ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ hft]
    generalize (env "f" * t) ^ k = Fk
    generalize t ^ (jn - 1) = Tn
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t ^ jn) ^ jp)) = Lm
    simp only [div_eq_mul_inv]
    generalize hEe : (env "d" + env "e" * t ^ jn) = E at hE0 ⊢
    simp only [h_m, h_n, h_p] at *
    try casesm* _ ∧ _
    field_simp
    push_cast
    ring

end

section
open OSR OSR.Calculus

/-- integration.rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show Section03_04.powerLogBinomialNondegenerateRestricted.Holds .real
  show ReductionHolds FieldInterpretation.real "x" Section03_04.powerLogBinomialNondegenerateRestricted.conditions Section03_04.powerLogBinomialNondegenerateRestricted.body Section03_04.powerLogBinomialNondegenerateRestricted.result Section03_04.powerLogBinomialNondegenerateRestricted.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.conditions rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.body rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.result rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate.integrals from rubi03_04Rule010XPowerTimesLinearInLogOfBinomialPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction with NeQ[d, 0] (numerically checked) -/
def rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.var "q"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.var "d") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.var "q"))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "p")) (.var "q")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1))))) (.var "p")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.var "x") (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.int (.var "q"),
    .gt (.var "q") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 9062
  description := "rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReduction with NeQ[d, 0] (numerically checked)"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:2" "3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p.m#2"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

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

/-- **3.4 #2** with `d ≠ 0` and `q > 0`, over ℝ: `d/dx log (c (d + e/x)^p) = -e p / (x (d x + e))`. -/
theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.conditions rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body
    rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.result rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate])
  rcases hkp : intValue? (env "p") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hm1] at h
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkq, hm1] at h
  have h_p : env "p" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have h_q : env "q" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hq : 0 < q := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_q] at hg
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((q : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hq0 : ¬ q < 0 := by omega
  have hq1 : ¬ q - 1 < 0 := by omega
  have e1 : intValue? (env "q" + -1 * 1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have e1' : intValue? (env "q" + -1) = some (q - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body →
      (¬w = 0 ∧ (j < 0 → ¬env "d" + env "e" * w⁻¹ = 0)) ∧ 0 < env "c" * (env "d" + env "e" * w⁻¹) ^ j := by
    intro w h
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkq, hm1, hq0] at h
    exact h
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [Defined, eval, FieldInterpretation.real, hkp, e1, e1', hm1, hq1]
    exact ⟨hD w hw, (hD w hw).1.1⟩
  · filter_upwards [hF] with w hw
    simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkq, hm1, hq0, hd0]
    exact hD w hw
  · simp only [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨ht0, -⟩, hpos⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) * t⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkp, e1, e1', hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body = (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ q := by
      simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, hkp, hkq, hm1]
    set di := (env "d")⁻¹ with hdi_def
    have hdd : env "d" * di = 1 := by rw [hdi_def]; exact mul_inv_cancel₀ hd0
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.result) =
        fun w => (env "e" + env "d" * w) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w⁻¹) ^ j)) ^ q * di +
          env "b" * env "e" * env "p" * env "q" * di * Φ "I1" w := by
      funext w
      simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkp, hkq, hm1, hdi_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hB : HasDerivAt (fun w => env "d" + env "e" * w⁻¹) (env "e" * (-(t ^ 2)⁻¹)) t :=
      ((hasDerivAt_inv ht0).const_mul (env "e")).const_add (env "d")
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t⁻¹) j hpos).comp t hB
    have hZ := mul_intCast_div_self_of_monomial_pos (env "c") (env "d" + env "e" * t⁻¹) j hpos
    have hA : HasDerivAt (fun w => env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w⁻¹) ^ j))
        (env "b" * ((j : ℝ) / (env "d" + env "e" * t⁻¹) * (env "e" * (-(t ^ 2)⁻¹)))) t :=
      (hL.const_mul (env "b")).const_add (env "a")
    have hAq := HasDerivAt.comp t (hasDerivAt_zpow q _ (Or.inr (by omega))) hA
    have hlin : HasDerivAt (fun w => env "e" + env "d" * w) (env "d") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "e")
    refine (((hlin.mul hAq).mul_const di).add (hΦ'.const_mul (env "b" * env "e" * env "p" * env "q" * di))).congr_deriv ?_
    simp only [Function.comp_def]
    have hAq1 : (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ q =
        (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) *
          (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    have ht2 : (t ^ 2)⁻¹ = t⁻¹ ^ 2 := by rw [inv_pow]
    have hT : t * t⁻¹ = 1 := mul_inv_cancel₀ ht0
    rw [hAq1, ht2]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) ^ (q - 1) = Aq1
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t⁻¹) ^ j)) = A
    generalize (j : ℝ) / (env "d" + env "e" * t⁻¹) = Z at hZ ⊢
    generalize t⁻¹ = Ti at hZ hT ⊢
    clear_value di
    simp only [h_p, h_q] at hdd ⊢
    linear_combination (-Aq1 * env "b" * di * (q : ℝ) * (Ti * env "d" * t + Ti * env "e" - env "d")) * hZ +
      (-Aq1 * env "b" * env "d" * di * (q : ℝ) * (-Z * env "d" + (j : ℝ))) * hT + (A * Aq1) * hdd

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.4 #4: rewriting as the same integral. -/
theorem rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_04Rule007PowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.4 #11: rewriting as the same integral. -/
theorem rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_04Rule015XPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.4 #15: rewriting as the same integral. -/
theorem rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_04Rule019LinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.4 #18: rewriting as the same integral. -/
theorem rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.conditions
      rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.body rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.result
      rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_real : rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_complex : rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_04Rule023XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.4 #2: lowering `q` by 1. -/
theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.conditions
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.body rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.result
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x⁻¹) p)) (q + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow (d + e * v⁻¹) p)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v⁻¹) p) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => d + e * v⁻¹) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_inv hba0).const_mul _).const_add _)).const_mul _)).const_mul
    _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q / (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q = W2 at *
  generalize I.ln (c * P.pow (d + e * t⁻¹) p) = ln1 at *
  generalize P.pow (d + e * t⁻¹) p = W3 at *
  generalize hz2 : d + e * t⁻¹ = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz2 hz4
  grind

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_real : rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.x rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.conditions rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.body rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.result
      rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.integrals rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 9) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .real :=
  rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .complex :=
  rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_04Rule002LogOfBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule002LogOfBinomialPowerReduction.conditions rubi03_04Rule002LogOfBinomialPowerReduction.body rubi03_04Rule002LogOfBinomialPowerReduction.result rubi03_04Rule002LogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule002LogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule002LogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨H6, H6, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨H6, H7⟩, H8⟩, fun _ => FunctionHasDerivativeAt.ln lc H8 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H7)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_04Rule002LogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule002LogOfBinomialPowerReduction.heads rubi03_04Rule002LogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule002LogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule002LogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule002LogOfBinomialPowerReduction.heads rubi03_04Rule002LogOfBinomialPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule002LogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule002LogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.conditions rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.body rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.result rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨H7, ⟨⟨H7, H8⟩, H9⟩, hp5.1⟩, H7, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hp3.1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X1) p)) ^ k1 = X4 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X1) p) = D1 at *
  generalize eD2 : d + e * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.conditions rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.body
        rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.result rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2]
  have hp2 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * P.pow x n) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * P.pow x n) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp3.2, hp4.2, hp5.2]
  refine ⟨⟨⟨H7, ⟨⟨H7, H8⟩, H9⟩, hp5.1⟩, H7, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨H7, H8⟩, H9⟩, hp3.1⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H9 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx3 : a + b * I.ln (c * P.pow (d + e * P.pow x n) p) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx4 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (d + e * X1) p = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X1) p)) ^ k1 = X4 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X1) p) = D1 at *
  generalize eD2 : d + e * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads], fun E _ =>
    rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule004PowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.conditions rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.body rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.result rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k2 : 𝕜)) (r := f ^ k2) k2 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hb1 : (f * x) ^ k2 = f ^ k2 * x ^ k2 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp6 := L.shift (v := f * x) (e := m + (k2 : 𝕜)) (r := P.pow (f * x) m * (f ^ k2
      * x ^ k2)) 1 k2 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H12 H13 H14 ⊢
  have hp7 := L.shift (v := d + e * x ^ k2) (e := p + -1) (r := P.pow (d + e * x ^ k2) p * (d + e
      * x ^ k2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2]
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz2 : (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H14) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1
      * (a + b * I.ln (c * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  have hp10 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  simp only [hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : f ^ k2 * (m + 1) ≠ 0 := by
    rw [show f ^ k2 * (m + 1) = f ^ k2 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k2 H2)) (hn1)
  refine ⟨⟨⟨hp6.1, ⟨⟨hp1.1, H12⟩, H13⟩, hp10.1⟩, hp1.1, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp2.1,
      ⟨⟨hp1.1, H12⟩, H13⟩, hp8.1⟩, hn2⟩, hp3.1, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x ^ k2) p ≠ 0 := (L.pow_ne H12)
  have hx2 : f ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * I.ln (c * P.pow (d + e * x ^ k2) p) ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx5 : d + e * x ^ k2 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize f ^ k2 = X3 at *
  generalize P.pow (d + e * X2) p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X2) p)) ^ k1 = X6 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X2) p) = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.conditions rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.body
        rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.result rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n, env "p" = p, env "q" = q at *
  obtain ⟨⟨k1, rfl⟩, Ho1, ⟨k2, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜)) (r := x ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f) (e := (k2 : 𝕜)) (r := f ^ k2) k2 (H2)
      (by ring) (rfl)
  have hp4 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k2 - 1) = x ^ k2
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H11) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + -1) (r := x ^ k2
      * x⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hb1 : (f * x) ^ k2 = f ^ k2 * x ^ k2 := by
    rw [show f * x = f * x by ring, mul_zpow]
  have hp6 := L.shift (v := f * x) (e := m + (k2 : 𝕜)) (r := P.pow (f * x) m * (f ^ k2
      * x ^ k2)) 1 k2 H10 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H12 H13 H14 ⊢
  have hp7 := L.shift (v := d + e * x ^ k2) (e := p + -1) (r := P.pow (d + e * x ^ k2) p * (d + e
      * x ^ k2)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2]
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz2 : (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ (k1 - 1) = (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H14) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e
      * x ^ k2) p)) (e := (k1 : 𝕜) + -1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1
      * (a + b * I.ln (c * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  have hp10 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) (e := (k1 : 𝕜) + -1
      * 1) (r := (a + b * I.ln (c * P.pow (d + e * x ^ k2) p)) ^ k1 * (a + b * I.ln (c
      * P.pow (d + e * x ^ k2) p))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H14))
      (by push_cast; ring) (hz2)
  simp only [hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : f * (m + 1) ≠ 0 := by
    rw [show f * (m + 1) = f * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : f ^ k2 * (m + 1) ≠ 0 := by
    rw [show f ^ k2 * (m + 1) = f ^ k2 * (m + 1) by ring]
    exact mul_ne_zero ((zpow_ne_zero k2 H2)) (hn1)
  refine ⟨⟨⟨hp6.1, ⟨⟨hp1.1, H12⟩, H13⟩, hp10.1⟩, hp1.1, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp2.1,
      ⟨⟨hp1.1, H12⟩, H13⟩, hp8.1⟩, hn2⟩, hp3.1, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x ^ k2) p ≠ 0 := (L.pow_ne H12)
  have hx2 : f ^ k2 ≠ 0 := (zpow_ne_zero k2 H2)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx4 : a + b * I.ln (c * P.pow (d + e * x ^ k2) p) ≠ 0 := (L.pow.ne_zero _ _ H14)
  have hx5 : d + e * x ^ k2 ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize x ^ k2 = X2 at *
  generalize f ^ k2 = X3 at *
  generalize P.pow (d + e * X2) p = X4 at *
  generalize I.ln (c * X4) = X5 at *
  generalize (a + b * I.ln (c * P.pow (d + e * X2) p)) ^ k1 = X6 at *
  generalize eD1 : a + b * I.ln (c * P.pow (d + e * X2) p) = D1 at *
  generalize eD2 : d + e * X2 = D2 at *
  generalize eD3 : m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.heads], fun E _ =>
    rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.heads rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule012XPowerTimesPowerOfLinearInLogOfBinomialPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.conditions rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.body rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.result rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "r" = r, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨-, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := r + 1) (r := P.pow (f + g * x) r * (f + g
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := r + 1 + -1) (r := P.pow (f + g * x) r) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := d + e * P.pow x n) (e := p + -1) (r := P.pow (d + e * P.pow x n) p
      * (d + e * P.pow x n)⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2]
  have hn1 : r + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : g * (r + 1) ≠ 0 := by
    rw [show g * (r + 1) = g * (r + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨hp4.1, hp1.1⟩, H11, (L.pow.ne_zero _ _ H12)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * P.pow x n) p ≠ 0 := (L.pow_ne H12)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hx3 : d + e * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn3 : r + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) p = X3 at *
  generalize I.ln (c * X3) = X4 at *
  generalize eD1 : d + e * X2 = D1 at *
  generalize eD2 : r + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads], fun E _ =>
    rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_04Rule018LinearPowerTimesLinearInLogOfBinomialPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

