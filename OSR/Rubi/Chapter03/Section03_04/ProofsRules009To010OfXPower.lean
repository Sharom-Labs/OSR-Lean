module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.Lemmas.Provenance
public import OSR.Rubi.Chapter03.Section03_04.StatedRules002To040
public import OSR.Toolkit.LogarithmProducts
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03.Lemmas
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives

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
    tauto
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

theorem rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi03_04Rule009XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi
