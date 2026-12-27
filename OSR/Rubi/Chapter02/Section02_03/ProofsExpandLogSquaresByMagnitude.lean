module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Expand squares of logarithms on the magnitude of the exponential base -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

abbrev logSquareLogTerm : Expr := .app1 .ln (mul (v "c") (.pow (base "d" "e" (v "x")) (v "n")))
abbrev logSquareBLog : Expr := mul (v "b") logSquareLogTerm
abbrev logSquareConstantOrder : Expr := mul (v "f") (sqExpr (v "a"))
abbrev logSquareVaryingOrder : Expr := mul (v "f") (add (mul (mul (.int 2) (v "a")) logSquareBLog) (sqExpr logSquareBLog))
abbrev logSquareOriginalOrder : Expr := mul (v "f") (sqExpr (add (v "a") logSquareBLog))
abbrev logSquareResidual : Expr :=
  mul (.pow (phase (v "F")) logSquareOriginalOrder) (.pow (magnitude (v "F")) logSquareVaryingOrder)

private theorem expand_principal_values {F : ℂ} (hF : F ≠ 0) (a b f l : ℂ) :
    let r := (‖F‖ : ℂ)
    F ^ (f * (a + b*l)^2) = r ^ (f*a^2) * ((F * r⁻¹) ^ (f * (a+b*l)^2) * r ^ (f * (2*a*(b*l)+(b*l)^2))) := by
  dsimp only
  let r := (‖F‖ : ℂ)
  have hr := norm_pos_iff.mpr hF
  have hr0 : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let w := F * r⁻¹
  have hw : w ≠ 0 := mul_ne_zero hF (inv_ne_zero hr0)
  have he : w * r = F := by simp [w, mul_assoc, hr0]
  change F ^ _ = r ^ _ * (w ^ _ * r ^ _)
  rw [Complex.cpow_def_of_ne_zero hF, Complex.cpow_def_of_ne_zero hw,
    Complex.cpow_def_of_ne_zero hr0, Complex.cpow_def_of_ne_zero hr0,
    ← Complex.exp_add, ← Complex.exp_add,
    ← he, Complex.log_mul_ofReal _ hr _ hw, Complex.ofReal_log hr.le]
  congr 1
  ring

private theorem expand_values {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) {F a b f l : 𝕜}
    (h : P.powDefined F (f * (a + b * l)^2)) :
    let u := I.fn .abs F
    let p := f * (a+b*l)^2
    let q := f * a^2
    let r := f * (2*a*(b*l)+(b*l)^2)
    u ≠ 0 ∧ P.powDefined (F*u⁻¹) p ∧ P.powDefined u q ∧ P.powDefined u r ∧
    P.pow u q * (P.pow (F*u⁻¹) p * P.pow u r) = P.pow F p := by
  dsimp only
  have hpos := S.pos (L.pow.ne_zero _ _ h)
  obtain ⟨hp, he⟩ := S.split h
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := f) hpos), hp, S.powPos hpos, S.powPos hpos, ?_⟩
  rw [mul_left_comm, ← S.addPow hpos, show f*a^2 + f*(2*a*(b*l)+(b*l)^2) = f*(a+b*l)^2 by ring, he]

/-- Extract the constant part of the expanded square; preserve the full phase. -/
def rubi02_03Rule088ExpandLogSquareOnMagnitude : CalculusRule :=
  { rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting with
    id := "integration.rubi02_03Rule088ExpandLogSquareOnMagnitude"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:73"
    offCutReal := []
    offCutComplex := []
    result := mul (.pow (magnitude (v "F")) logSquareConstantOrder) (v "I1")
    integrals := [("I1", logSquareResidual)]
    conditions := [] }

private theorem rubi02_03Rule088ExpandLogSquareOnMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi02_03Rule088ExpandLogSquareOnMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule088ExpandLogSquareOnMagnitude, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting, logSquareResidual, logSquareConstantOrder, logSquareVaryingOrder, logSquareOriginalOrder,
    logSquareBLog, logSquareLogTerm, phase, magnitude, mul, add, base, sqExpr, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at ht ⊢
  obtain ⟨hlog, hpow⟩ := ht
  obtain ⟨h0, hp, hq, hr, he⟩ := expand_values L S hpow
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "F")) (env "f" * env "a"^2), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ⟨S.absDefined _, hq⟩, ?_⟩
  · exact ⟨⟨⟨S.absDefined _, h0⟩, hlog, hp⟩, S.absDefined _, ⟨hlog, hlog⟩, hr⟩
  · simpa only [zero_add] using he

theorem rubi02_03Rule088ExpandLogSquareOnMagnitude_holds_real : rubi02_03Rule088ExpandLogSquareOnMagnitude.HoldsForAllExponents .real :=
  rubi02_03Rule088ExpandLogSquareOnMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi02_03Rule088ExpandLogSquareOnMagnitude_holds_off_all_cuts : rubi02_03Rule088ExpandLogSquareOnMagnitude.HoldsOffAllCuts .complex :=
  rubi02_03Rule088ExpandLogSquareOnMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

open Filter Topology in
theorem rubi02_03Rule088ExpandLogSquareOnMagnitude_holds_complex : rubi02_03Rule088ExpandLogSquareOnMagnitude.HoldsForAllExponents .complex := by
  intro env hc t hF
  let c : ℂ := (‖env "F"‖ : ℂ) ^ (env "f" * env "a"^2)
  have hF0 : env "F" ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi02_03Rule088ExpandLogSquareOnMagnitude, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting, HasValueOffCuts, evalWithPowers,
      Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex] at h
    exact h.2
  have hr0 : (‖env "F"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hF0)
  have hw := mul_ne_zero hF0 (inv_ne_zero hr0)
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    filter_upwards [hF] with x hx
    simp [rubi02_03Rule088ExpandLogSquareOnMagnitude, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting, HasValueOffCuts, evalWithPowers, logSquareResidual,
      logSquareOriginalOrder, logSquareVaryingOrder, logSquareBLog, logSquareLogTerm, phase, magnitude,
      base, mul, add, v, inv, sqExpr, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, FieldInterpretation.complex,
      Complex.cpow_neg_one, hr0, hw] at hx ⊢
    tauto
  · intro Φ hΦ
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · simp [rubi02_03Rule088ExpandLogSquareOnMagnitude, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting, HasValueOffCuts, evalWithPowers, logSquareConstantOrder,
        magnitude, mul, v, sqExpr, assignmentWithIntegralValues, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, PrincipalDomain.complex, FieldInterpretation.complex, intValue?_eq_some_iff, hr0]
      exact .inl ⟨2, by norm_num, by omega⟩

    · have h := (hΦ _ (List.mem_singleton.2 rfl)).const_mul c
      have e := expand_principal_values hF0 (env "a") (env "b") (env "f")
        (Complex.log (env "c" * (env "d" + env "e" * t) ^ env "n"))
      simp [rubi02_03Rule088ExpandLogSquareOnMagnitude, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting, evalWithPowers, logSquareResidual, logSquareOriginalOrder,
        logSquareVaryingOrder, logSquareConstantOrder, logSquareBLog, logSquareLogTerm, phase, magnitude,
        base, mul, add, v, inv, sqExpr, PowerExtension.complex, FieldInterpretation.complex,
        Complex.cpow_neg_one, Complex.cpow_natCast, assignmentWithIntegralValues, c] at h ⊢
      refine h.congr_deriv ?_
      exact e.symm

/-- Extract the constant part of the expanded square; preserve the full phase. -/
def rubi02_03Rule090ExpandLogSquareOnMagnitude : CalculusRule :=
  { rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting with
    id := "integration.rubi02_03Rule090ExpandLogSquareOnMagnitude"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:75"
    offCutReal := []
    offCutComplex := []
    result := mul (.pow (magnitude (v "F")) logSquareConstantOrder) (v "I1")
    integrals := [("I1", mul (.pow (base "g" "h" (v "x")) (v "m")) logSquareResidual)]
    conditions := [] }

private theorem rubi02_03Rule090ExpandLogSquareOnMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (S : Laws I P) :
    let r := rubi02_03Rule090ExpandLogSquareOnMagnitude
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule090ExpandLogSquareOnMagnitude, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting, logSquareResidual, logSquareConstantOrder, logSquareVaryingOrder, logSquareOriginalOrder,
    logSquareBLog, logSquareLogTerm, phase, magnitude, mul, add, base, sqExpr, inv, v] at ht ⊢
  read_rule at ht ⊢
  simp only [Bool.false_and, Bool.false_eq_true, false_and, false_or] at ht ⊢
  obtain ⟨hw, hlog, hpow⟩ := ht
  obtain ⟨h0, hp, hq, hr, he⟩ := expand_values L S hpow
  refine ⟨fun _ => 0, fun _ => P.pow (I.fn .abs (env "F")) (env "f" * env "a"^2), 0,
    fun _ _ => by simp, hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ⟨S.absDefined _, hq⟩, ?_⟩
  · exact ⟨hw, ⟨⟨⟨S.absDefined _, h0⟩, hlog, hp⟩, S.absDefined _, ⟨hlog, hlog⟩, hr⟩⟩
  · rw [zero_add, mul_left_comm, he]

theorem rubi02_03Rule090ExpandLogSquareOnMagnitude_holds_real : rubi02_03Rule090ExpandLogSquareOnMagnitude.HoldsForAllExponents .real :=
  rubi02_03Rule090ExpandLogSquareOnMagnitude_holds_of_laws InterpretationLaws.real MagnitudePowerTransfer.real

theorem rubi02_03Rule090ExpandLogSquareOnMagnitude_holds_off_all_cuts : rubi02_03Rule090ExpandLogSquareOnMagnitude.HoldsOffAllCuts .complex :=
  rubi02_03Rule090ExpandLogSquareOnMagnitude_holds_of_laws InterpretationLaws.complex MagnitudePowerTransfer.complex

open Filter Topology in
theorem rubi02_03Rule090ExpandLogSquareOnMagnitude_holds_complex : rubi02_03Rule090ExpandLogSquareOnMagnitude.HoldsForAllExponents .complex := by
  intro env hc t hF
  let c : ℂ := (‖env "F"‖ : ℂ) ^ (env "f" * env "a"^2)
  have hF0 : env "F" ≠ 0 := by
    have h := hF.self_of_nhds
    simp [rubi02_03Rule090ExpandLogSquareOnMagnitude, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting, HasValueOffCuts, evalWithPowers,
      Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex] at h
    exact h.2.2
  have hr0 : (‖env "F"‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hF0)
  have hw := mul_ne_zero hF0 (inv_ne_zero hr0)
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    filter_upwards [hF] with x hx
    simp [rubi02_03Rule090ExpandLogSquareOnMagnitude, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting, HasValueOffCuts, evalWithPowers, logSquareResidual,
      logSquareOriginalOrder, logSquareVaryingOrder, logSquareBLog, logSquareLogTerm, phase, magnitude,
      base, mul, add, v, inv, sqExpr, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex, FieldInterpretation.complex,
      Complex.cpow_neg_one, hr0, hw] at hx ⊢
    tauto
  · intro Φ hΦ
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · simp [rubi02_03Rule090ExpandLogSquareOnMagnitude, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting, HasValueOffCuts, evalWithPowers, logSquareConstantOrder,
        magnitude, mul, v, sqExpr, assignmentWithIntegralValues, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
        CalculusRule.residualIntegralHoles, PrincipalDomain.complex, FieldInterpretation.complex, intValue?_eq_some_iff, hr0]
      exact .inl ⟨2, by norm_num, by omega⟩

    · have h := (hΦ _ (List.mem_singleton.2 rfl)).const_mul c
      have e := expand_principal_values hF0 (env "a") (env "b") (env "f")
        (Complex.log (env "c" * (env "d" + env "e" * t) ^ env "n"))
      simp [rubi02_03Rule090ExpandLogSquareOnMagnitude, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting, evalWithPowers, logSquareResidual, logSquareOriginalOrder,
        logSquareVaryingOrder, logSquareConstantOrder, logSquareBLog, logSquareLogTerm, phase, magnitude,
        base, mul, add, v, inv, sqExpr, PowerExtension.complex, FieldInterpretation.complex,
        Complex.cpow_neg_one, Complex.cpow_natCast, assignmentWithIntegralValues, c] at h ⊢
      refine h.congr_deriv ?_
      rw [mul_left_comm]
      simpa only [mul_assoc] using congrArg (fun z => (env "g" + env "h" * t) ^ env "m" * z) e.symm

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "F" then 2 else 1
    AllConditionsHold .real .real env rubi02_03Rule088ExpandLogSquareOnMagnitude.conditions ∧
    TermIsDefined .real .real env rubi02_03Rule088ExpandLogSquareOnMagnitude.body := by
  norm_num [rubi02_03Rule088ExpandLogSquareOnMagnitude, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "F" then 2 else 1
    AllConditionsHold .complex .complex env rubi02_03Rule088ExpandLogSquareOnMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi02_03Rule088ExpandLogSquareOnMagnitude.body := by
  norm_num [rubi02_03Rule088ExpandLogSquareOnMagnitude, rubi02_03Rule088ExpOfSquareOfLinearInLogOfLinearPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "F" then 2 else 1
    AllConditionsHold .real .real env rubi02_03Rule090ExpandLogSquareOnMagnitude.conditions ∧
    TermIsDefined .real .real env rubi02_03Rule090ExpandLogSquareOnMagnitude.body := by
  norm_num [rubi02_03Rule090ExpandLogSquareOnMagnitude, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "F" then 2 else 1
    AllConditionsHold .complex .complex env rubi02_03Rule090ExpandLogSquareOnMagnitude.conditions ∧
    TermIsDefined .complex .complex env rubi02_03Rule090ExpandLogSquareOnMagnitude.body := by
  norm_num [rubi02_03Rule090ExpandLogSquareOnMagnitude, rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting,
    AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi
