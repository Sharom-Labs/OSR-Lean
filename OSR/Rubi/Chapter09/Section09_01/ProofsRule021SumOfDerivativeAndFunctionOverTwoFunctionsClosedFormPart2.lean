module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Nonconstant
public import OSR.Rubi.Chapter09.Section09_01.StatedRules009To021
public import OSR.Toolkit.EllipticPiComplex
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.SubstitutionDomain
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 9.1: `∫ (f' g - f g') / (f g) dx = ln(f / g)`

Over ℝ the result is `ln |f / g|`, which has a value where the integrand has one. Over ℂ the points where
`f / g` is on the branch cut are left out; there `f / g` must not be constant, because a negative constant
is on the cut everywhere. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm` over ℝ for both signs of `f / g`. -/
def rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormAbsoluteValueForm : CalculusRule := {rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm with
  id := rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm.id ++ "AbsoluteValueForm"
  result := .app1 .ln (.app1 .abs (.app2 .mul (.fn "f" (.args [.var "x"])) (.pow (.fn "g" (.args [.var "x"])) (.int (-1)))))}

noncomputable def rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormAbsoluteValueForm.heads : List HeadSemantics := [OSR.Heads.derivative]

theorem rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormAbsoluteValueForm.heads rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormAbsoluteValueForm.heads, Heads.derivative], fun E hE => by
    have rd := derivativeHeadHasItsMeaning_real (by simp [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormAbsoluteValueForm.heads]) hE
    refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
    rw [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormAbsoluteValueForm, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm] at hF ⊢
    read_rule at hF ⊢
    have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
    have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
    have h0 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).ext.fn "f" [v] ≠ 0 ∧ (FieldInterpretation.real.withHeadInterpretation E).ext.fn "g" [v] ≠ 0 :=
      hF.mono fun v hv => by simpa using hv.2.2
    obtain ⟨f0, g0⟩ := h0.self_of_nhds
    refine ⟨_, _, (Real.hasDerivAt_log (mul_ne_zero f0 (inv_ne_zero g0))).comp t
      (k1.self_of_nhds.fun_mul (k2.self_of_nhds.fun_inv g0)), ?_, (hF.and h0).mono fun v hv => ?_⟩
    · field_simp
    · obtain ⟨f1, g1⟩ := hv.2
      rw [ln_defined_abs_real, ln_abs_real]
      exact ⟨⟨⟨by tauto, trivial⟩, mul_ne_zero f1 (inv_ne_zero g1)⟩, rfl⟩⟩

/-- `rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm` over ℂ, off the branch cut, where `f / g` is not constant. -/
def rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction : CalculusRule := {rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm with
  id := rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm.id ++ "NonconstantFunction"
  conditions := [.pred Heads.nonconstantSymbol "x"
    (.args [.app2 .mul (.fn "f" (.args [.var "x"])) (.pow (.fn "g" (.args [.var "x"])) (.int (-1)))]) (.args [])]
  offCutComplex := [.app2 .mul (.fn "f" (.args [.var "x"])) (.pow (.fn "g" (.args [.var "x"])) (.int (-1)))]}

noncomputable def rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.nonconstant]

theorem rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction.heads rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction.heads, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => ?_) fun E hE env hcs t hF hC => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction.heads]) hE
    have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction.heads]) hE
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_
    replace hc := L.allConditionsHold_of_conditions hc
    rw [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction] at hc
    simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
    read_rule at hc
    obtain rfl := List.mem_singleton.1 he
    obtain hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    rw [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm] at hF
    read_rule at hF
    have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
    have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
    have h0 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "f" [v] ≠ 0 ∧ (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "g" [v] ≠ 0 :=
      hF.mono fun v hv => by simpa using hv.2.2
    refine ⟨hF.and h0 |>.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (HasNonzeroDerivativeNear.of_not_eventually_const (u := fun v =>
      (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "f" [v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "g" [v])⁻¹) ?_ ?_).congr fun v => ?_⟩
    · obtain ⟨hv, f1, g1⟩ := hv
      read_rule
      tauto
    · filter_upwards [k1, k2, h0] with v d1 d2 h0
      exact (d1.fun_mul (d2.fun_inv h0.2)).differentiableAt
    · simp only [toInt?_neg_one] at hc
      simpa using (rn _).1 hc.2 t ((hF.and h0).mono fun v hv => by
        obtain ⟨hv, f1, g1⟩ := hv
        simp
        tauto)
    · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      read_rule
      try rfl
  · have L := InterpretationLaws.complexWithHeads E
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction.heads]) hE
    obtain hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    rw [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm] at hF
    read_rule at hF
    have k1 := rd.near (f := "f") (hF.mono fun v hv => by tauto)
    have k2 := rd.near (f := "g") (hF.mono fun v hv => by tauto)
    have h0 : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "f" [v] ≠ 0 ∧ (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "g" [v] ≠ 0 :=
      hF.mono fun v hv => by simpa using hv.2.2
    replace hC := hC.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ hv _ (List.mem_singleton.2 rfl)
    read_rule at hC
    obtain ⟨f0, g0⟩ := h0.self_of_nhds
    refine L.hasDerivAt_evalWithPowers_of_hasDerivAt ((Complex.hasDerivAt_log hC.self_of_nhds).comp t
      (k1.self_of_nhds.fun_mul (k2.self_of_nhds.fun_inv g0))) ?_ ((hF.and (h0.and hC)).mono fun v hv => ?_)
    · rw [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm]
      read_rule
      field_simp
    · obtain ⟨hv, ⟨f1, g1⟩, hs⟩ := hv
      rw [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormNonconstantFunction, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm]
      read_rule
      exact ⟨⟨by tauto, mul_ne_zero f1 (inv_ne_zero g1)⟩, rfl⟩

end

end OSR.Rubi
