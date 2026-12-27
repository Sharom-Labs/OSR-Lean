module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Nonconstant
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `∫ q y'/y dx = q ln(k y)` for an unknown function `y`

Over ℝ the result is `q ln|k y|`, which has a value where the integrand has one. Over ℂ the points where `k y` is
on the branch cut are left out; there `y` must not be constant, because then `k y` can be on the cut everywhere. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi09_03Rule005DerivativeOverFunctionClosedForm` over ℝ for both signs of `k y`. -/
def rubi09_03Rule005DerivativeOverFunctionClosedFormAbsoluteValueForm : CalculusRule := {rubi09_03Rule005DerivativeOverFunctionClosedForm with
  id := rubi09_03Rule005DerivativeOverFunctionClosedForm.id ++ "AbsoluteValueForm"
  result := .app2 .mul (.var "q") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [.var "q"])) (.fn "y" (.args [.var "x"])))))}

noncomputable def rubi09_03Rule005DerivativeOverFunctionClosedFormAbsoluteValueForm.heads : List HeadSemantics := [OSR.Heads.derivative]

theorem rubi09_03Rule005DerivativeOverFunctionClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule005DerivativeOverFunctionClosedFormAbsoluteValueForm.heads rubi09_03Rule005DerivativeOverFunctionClosedFormAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule005DerivativeOverFunctionClosedFormAbsoluteValueForm.heads, Heads.derivative], fun E hE => by
    have rd := derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule005DerivativeOverFunctionClosedFormAbsoluteValueForm.heads]) hE
    refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
    simp only [rubi09_03Rule005DerivativeOverFunctionClosedFormAbsoluteValueForm, rubi09_03Rule005DerivativeOverFunctionClosedForm] at hc hF ⊢
    read_powers at hc hF ⊢
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "y" [v]) ((FieldInterpretation.real.withHeadInterpretation E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "y" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
    have h0 := hF.self_of_nhds.2.2
    refine ⟨_, _, ((Real.hasDerivAt_log (mul_ne_zero hc.2.2 h0)).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"),
      ?_, hF.mono fun v hv => ?_⟩
    · have := hc.2.2
      field_simp
    · rw [ln_defined_abs_real, ln_abs_real]
      exact ⟨⟨⟨⟨hc.2.1, hv.2.1⟩, trivial⟩, mul_ne_zero hc.2.2 hv.2.2⟩, rfl⟩⟩

/-- `rubi09_03Rule005DerivativeOverFunctionClosedForm` over ℂ, off the branch cut, where `y` is not constant. -/
def rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction : CalculusRule := {rubi09_03Rule005DerivativeOverFunctionClosedForm with
  id := rubi09_03Rule005DerivativeOverFunctionClosedForm.id ++ "NonconstantFunction"
  conditions := rubi09_03Rule005DerivativeOverFunctionClosedForm.conditions ++ [.pred Heads.nonconstantSymbol "x" (.args [.fn "y" (.args [.var "x"])]) (.args [])]
  offCutComplex := [.app2 .mul (.fn "k" (.args [.var "q"])) (.fn "y" (.args [.var "x"]))]}

noncomputable def rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.nonconstant]

theorem rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction.heads rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction, rubi09_03Rule005DerivativeOverFunctionClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction.heads, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_) fun E hE env hc t hF hC => ?_
  all_goals
    have L := InterpretationLaws.complexWithHeads E
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction, rubi09_03Rule005DerivativeOverFunctionClosedForm, List.cons_append, List.nil_append] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v]) ((FieldInterpretation.complex.withHeadInterpretation E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
  · have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction.heads]) hE
    obtain rfl := List.mem_singleton.1 he
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v] := HasNonzeroDerivativeNear.of_not_eventually_const (k1.mono fun v hv => hv.differentiableAt)
      (by simpa using (rn _).1 hc.2.2.2 t (hF.mono fun v hv => by simpa using hv.2.1))
    refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"]) (by tauto)).congr fun v => ?_⟩
    · rw [show rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction.x = "x" from rfl]
      read_powers
      exact ⟨hc.2.1.1, hv.2.1⟩
    · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction.x = "x" from rfl]
      read_powers
  · replace hC := hC.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ hv _ (List.mem_singleton.2 rfl)
    read_powers at hC
    have h0 := hF.self_of_nhds.2.2
    have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"] ≠ 0 := by tauto
    refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (((Complex.hasDerivAt_log hC.self_of_nhds).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"))
      ?_ (hF.mono fun v hv => ?_)
    · simp only [rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction, rubi09_03Rule005DerivativeOverFunctionClosedForm]
      read_powers
      field_simp
    · simp only [rubi09_03Rule005DerivativeOverFunctionClosedFormNonconstantFunction, rubi09_03Rule005DerivativeOverFunctionClosedForm]
      read_powers
      exact ⟨⟨⟨hc.2.1.1, hv.2.1⟩, mul_ne_zero hk hv.2.2⟩, rfl⟩

/-- `rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm` over ℝ for both signs of `k y`. -/
def rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm : CalculusRule := {rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm with
  id := rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm.id ++ "AbsoluteValueForm"
  result := .app2 .mul (.var "q") (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [.var "q"])) (.app2 .mul (.fn "y" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))))))}

noncomputable def rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm.heads : List HeadSemantics := [OSR.Heads.derivative]

theorem rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm.heads rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm.heads, Heads.derivative], fun E hE => by
    have rd := derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm.heads]) hE
    refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
    simp only [rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormAbsoluteValueForm, rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm] at hc hF ⊢
    read_powers at hc hF ⊢
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v]) ((FieldInterpretation.real.withHeadInterpretation E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (FieldInterpretation.real.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.real.withHeadInterpretation E).ext.fn "w" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
    have h0 := hF.self_of_nhds.2.2
    refine ⟨_, _, ((Real.hasDerivAt_log (mul_ne_zero hc.2.2 h0)).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"),
      ?_, hF.mono fun v hv => ?_⟩
    · have := hc.2.2
      field_simp
    · rw [ln_defined_abs_real, ln_abs_real]
      exact ⟨⟨⟨⟨hc.2.1, hv.2.1⟩, trivial⟩, mul_ne_zero hc.2.2 hv.2.2⟩, rfl⟩⟩

/-- `rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm` over ℂ, off the branch cut, where `y` is not constant. -/
def rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction : CalculusRule := {rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm with
  id := rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm.id ++ "NonconstantFunction"
  conditions := rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm.conditions ++ [.pred Heads.nonconstantSymbol "x" (.args [.app2 .mul (.fn "y" (.args [.var "x"])) (.fn "w" (.args [.var "x"]))]) (.args [])]
  offCutComplex := [.app2 .mul (.fn "k" (.args [.var "q"])) (.app2 .mul (.fn "y" (.args [.var "x"])) (.fn "w" (.args [.var "x"])))]}

noncomputable def rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads : List HeadSemantics := [OSR.Heads.derivative, OSR.Heads.nonconstant]

theorem rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction, rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads, Heads.derivative, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t hF e he => ?_) fun E hE env hc t hF hC => ?_
  all_goals
    have L := InterpretationLaws.complexWithHeads E
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads]) hE
    replace hc := L.allConditionsHold_of_conditions hc
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction, rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm, List.cons_append, List.nil_append] at hc hF
    read_powers at hc hF
    have k1 : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]) ((FieldInterpretation.complex.withHeadInterpretation E).ext.bind ⟨"calculus1", "diff"⟩ [fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v]] [v]) v :=
      hF.mono fun v hv => by
        rw [rd.val]
        exact ((rd.dom _ _).1 hv.1.2).2.hasDerivAt
  · have rn := nonconstantHeadHasItsMeaning_complex (by simp [rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction.heads]) hE
    obtain rfl := List.mem_singleton.1 he
    have hn : HasNonzeroDerivativeNear t fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "y" [v] * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "w" [v] := HasNonzeroDerivativeNear.of_not_eventually_const (k1.mono fun v hv => hv.differentiableAt)
      (by simpa using (rn _).1 hc.2.2.2 t (hF.mono fun v hv => by simpa using hv.2.1))
    refine ⟨hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, (hn.const_mul (c := (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"]) (by tauto)).congr fun v => ?_⟩
    · rw [show rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction.x = "x" from rfl]
      read_powers
      exact ⟨hc.2.1.1, hv.2.1⟩
    · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, show rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction.x = "x" from rfl]
      read_powers
  · replace hC := hC.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1 ▸ hv _ (List.mem_singleton.2 rfl)
    read_powers at hC
    have h0 := hF.self_of_nhds.2.2
    have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "q"] ≠ 0 := by tauto
    refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (((Complex.hasDerivAt_log hC.self_of_nhds).comp t (k1.self_of_nhds.const_mul _)).const_mul (env "q"))
      ?_ (hF.mono fun v hv => ?_)
    · simp only [rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction, rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm]
      read_powers
      field_simp
    · simp only [rubi09_03Rule006DerivativeOverTwoFunctionsClosedFormNonconstantFunction, rubi09_03Rule006DerivativeOverTwoFunctionsClosedForm]
      read_powers
      exact ⟨⟨⟨hc.2.1.1, hv.2.1⟩, mul_ne_zero hk hv.2.2⟩, rfl⟩

end

end OSR.Rubi
