module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.SymbolicDerivative.Laws
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_01_01_01.Lemmas
import OSR.Rubi.Chapter01.Section01_01_01_01.RuleLemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.ConditionHoldsWithPowers _root_.OSR.FractionalPower.DefinedWithPowers _root_.OSR.FractionalPower.evalWithPowers _root_.OSR.FractionalPower.PowerExtension.real _root_.OSR.FractionalPower.PowerExtension.complex _root_.OSR.FieldInterpretation.real
  _root_.OSR.FieldInterpretation.complex Function.update _root_.OSR.Toolkit.variableTimesPowerMOfF _root_.OSR.Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  _root_.OSR.Toolkit.powerPOfTrinomialInXPowerN _root_.OSR.Toolkit.xPower _root_.OSR.Toolkit.mPlusNExpression

/-- Release 1.1.1.1 #37: at `i = 2`, `p = 1/4`, all other constants `1` and `x = -1` the integrand
is defined, but the integral contains a power of `x` with exponent in `1/2 + ℤ`. -/
theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting_not_holds_real : ¬rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1/4 else if s = "i" then 2 else 1
  have hcs : ∀ c ∈ rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting, env]
    exact fun k hk => Section01.not_int_of_int_mul_eq_of_not_dvd 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq_some_iff _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting.body := by
    simp [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      hne.mono fun x hx => Or.inl (sq_pos_of_ne_zero hx)⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting, env] at hI
  exact hI.elim (by norm_num) (Section01.not_int_of_int_mul_eq_of_not_dvd (3) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting_not_holds_complex : ¬rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1/4 else if s = "i" then 2 else 1
  have hcs : ∀ c ∈ rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex
      env c := by
    simp [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting, env]
    exact fun k hk => Section01.not_int_of_int_mul_eq_of_not_dvd 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq_some_iff _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting.body := by
    simp [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 1, by norm_num⟩,
      hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      Section01_01_01_01.eventually_sq_mem_slitPlane_near_neg_one.mono fun x hx => Or.inl hx⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_01_01Rule037FunctionTimesTwoXPowersRewriting, env] at hI
  exact hI.elim Section01.neg_one_not_mem_slitPlane (Section01.not_int_of_int_mul_eq_of_not_dvd (3) 2 (by norm_num) (by norm_num))

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_01Version4_16Rule002XPowerClosedForm` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Version4_16Rule002XPowerClosedForm.conditions rubi01_01_01_01Version4_16Rule002XPowerClosedForm.body
      rubi01_01_01_01Version4_16Rule002XPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Version4_16Rule002XPowerClosedForm, Toolkit.exponentPlusOne,
    FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers] at hcs hF ⊢
  have hm : env "m" + 1 ≠ 0 := fun h => hcs (by linear_combination h)
  have h0 := hF.self_of_nhds
  have ht := K.ne_zero _ _ h0
  refine ⟨⟨hF.mono fun v hv => K.defined_of_eq_add_int 1 hv (by push_cast; ring), Or.inl hm⟩, ?_⟩
  convert (K.hasDerivAt_pow_div (K.defined_of_eq_add_int 1 h0 (by push_cast; ring) : P.powDefined t (env "m" + 1))).mul_const (P.pow (env "m" + 1) (-1)) using 1
  rw [K.pow_neg_one, K.pow_eq_pow_mul_zpow 1 ht (show env "m" + 1 = env "m" + ((1:ℤ):𝕜) by push_cast; ring)]
  field_simp

theorem rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_real : rubi01_01_01_01Version4_16Rule002XPowerClosedForm.HoldsForAllExponents .real :=
  rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_complex : rubi01_01_01_01Version4_16Rule002XPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (a + b x)^m = (a + b x)^(m+1)/(b (m+1)), when b (m+1) ≠ 0 -/
def rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4"
  shape := .antideriv; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "m"))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int (-1))))
  independent := ["a", "b", "m"]
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 7000
  description := "∫ (a + b x)^m = (a + b x)^(m+1)/(b (m+1)), when b (m+1) ≠ 0"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m:4" "1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m#4"

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.conditions rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.body
      rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m at *
  obtain ⟨-, hb, hm⟩ := hcs
  have h0 := hF.self_of_nhds
  have hA := K.ne_zero _ _ h0
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  convert (K.hasDerivAt_affine_pow_div (K.defined_add_one h0)).mul_const (P.pow (b * (m + 1)) (-1)) using 1
  rw [K.pow_neg_one, K.pow_add_one m hA]
  field_simp

theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_real : rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_complex : rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_off_all_cuts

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase.conditions rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase.body rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hb
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Defined, eval, hm] at h
  norm_num [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Defined, eval, hm, hb] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Toolkit.aPowerM, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList, hm, hb]
  all_goals grind -ring

theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase_holds_real_integer_exponents : rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase.Holds .real :=
  rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase_holds_complex_integer_exponents : rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase.Holds .complex :=
  rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Counterexample.**  Near `-1`, `1 · x^(-1)` is defined, but `ln(-1)` is
not (`transc1#ln` is defined on the positive reals). -/
theorem rubi01_01_01_01Version4_16Rule001OneOverXClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.Holds .real := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" [] rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.body rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.result
  rw [antiderivativeHoldsUnderConditions_nil]
  refine not_antiderivativeHolds_of_result_undefined (fun _ => 0) (-1) ?_ ?_
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℝ) ≠ 0)] with v hv
    simp only [rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, Defined, eval, FieldInterpretation.toInt?_cast]
    simp [Function.update_self, hv]
  · simp [rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, Defined, eval, FieldInterpretation.real]

theorem rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_real_integer_exponents : rubi01_01_01_01Version4_16Rule002XPowerClosedForm.Holds .real := rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_complex_integer_exponents : rubi01_01_01_01Version4_16Rule002XPowerClosedForm.Holds .complex := rubi01_01_01_01Version4_16Rule002XPowerClosedForm_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology

/-- **Counterexample** to `∫ 1/x = log x` over ℂ, at the cut: near `x = -1`
the integrand is defined, but `log` is not continuous at `-1`. -/
theorem rubi01_01_01_01Version4_16Rule001OneOverXClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.Holds .complex := by
  show ¬ AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" [] rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.body rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.result
  rw [antiderivativeHoldsUnderConditions_nil]
  intro h
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), Defined FieldInterpretation.complex (Function.update (fun _ => 0) "x" v)
      rubi01_01_01_01Version4_16Rule001OneOverXClosedForm.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_neg_one, hv]
  have hc := (h (fun _ => 0) (-1) hF).2.continuousAt
  apply not_continuousAt_comp_log_of_jump (fun _ l => l) (by fun_prop) (by
    intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos])
  convert hc using 1
  funext w
  simp [rubi01_01_01_01Version4_16Rule001OneOverXClosedForm, eval, FieldInterpretation.complex]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **1.1.1.1 #4** with `b (m + 1) ≠ 0`. -/
theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.conditions rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.body
      rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.result := by
  intro env hc t hF
  have hbm : env "b" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk : I.toInt? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, Defined, eval, hk] at h
  have hmk : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m" + 1) = some (k + 1) :=
    (I.toInt?_eq _ _).2 (by rw [hmk]; push_cast; ring)
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.body ↔
      (k < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, Defined, eval, hk]
  have hDG : ∀ w, Defined I (Function.update env "x" w) rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.result ↔
      (k + 1 < 0 → env "a" + env "b" * w ≠ 0) := by
    intro w
    simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, Defined, eval, hk1, Toolkit.toInt_neg_one, hbm]
  have hE : ∀ w, eval I (Function.update env "x" w) rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.result =
      (env "a" + env "b" * w) ^ (k + 1) * (env "b" * (env "m" + 1))⁻¹ := by
    intro w
    simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, eval, hk1, Toolkit.toInt_neg_one]
  have hEF : eval I (Function.update env "x" t) rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.body =
      (env "a" + env "b" * t) ^ k := by
    simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, eval, hk]
  have ht := (hD t).1 hF.self_of_nhds
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    exact (hDG w).2 fun h => (hD w).1 hw (by omega)
  · have hne : env "a" + env "b" * t ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k + 1 < 0
      · exact Or.inl (ht (by omega))
      · exact Or.inr (by omega)
    have hfun : (fun w => eval I (Function.update env "x" w) rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.result) =
        fun w => (env "a" + env "b" * w) ^ (k + 1) * (env "b" * (env "m" + 1))⁻¹ := funext hE
    rw [hEF, hfun]
    refine ((HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hne)
      (((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a"))).mul_const _).congr_deriv ?_
    rw [add_sub_cancel_right]
    rw [hmk] at hbm ⊢
    have hb0 : env "b" ≠ 0 := left_ne_zero_of_mul hbm
    have hk0 : (k : 𝕜) + 1 ≠ 0 := right_ne_zero_of_mul hbm
    push_cast
    field_simp

theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.Holds .real :=
  rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate.Holds .complex :=
  rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm_holds_complex_integer_exponents : rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, Toolkit.conditionNotMinusOne, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm_holds_complex : rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, Toolkit.conditionNotMinusOne, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm_holds_real : rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, Toolkit.conditionNotMinusOne, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm_holds_real_integer_exponents : rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate, Toolkit.conditionNotMinusOne, Toolkit.variableExpression]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      have h1 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_01_01_01Version4_16Rule004LinearPowerClosedForm, Toolkit.conditionNotMinusOne, Toolkit.variableExpression])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_01Version4_16Rule004LinearPowerClosedFormNondegenerate_holds_real_integer_exponents
