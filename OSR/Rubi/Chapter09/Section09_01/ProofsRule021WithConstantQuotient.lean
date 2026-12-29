module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Heads.Identity
public import OSR.Rubi.Chapter09.Section09_01.StatedRules009To021
public import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- When `f / g` is constant, even a negative quotient gives a constant principal logarithm. -/
def rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient : CalculusRule :=
  { rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm with
    id := rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm.id ++ "ConstantQuotient"
    conditions := [.pred Heads.constant.sym "x"
      (.args [.app2 .mul (.fn "f" (.args [.var "x"])) (.pow (.fn "g" (.args [.var "x"])) (.int (-1)))]) (.args [])] }

noncomputable def rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient.heads : List HeadSemantics :=
  [Heads.derivative, Heads.constant]

theorem rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient.heads
      rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient.heads,
    Heads.derivative, Heads.constant], fun E hE => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have rd := derivativeHeadHasItsMeaning_complex
    (by simp [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient.heads]) hE
  have hcst := hE _ (show Heads.constant ∈ rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient.heads from by simp
    [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient.heads]) _ rfl
  refine (InterpretationLaws.complexWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedFormConstantQuotient,
    rubi09_01Rule021SumOfDerivativeAndFunctionOverTwoFunctionsClosedForm] at hF hc ⊢
  simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents
    (InterpretationLaws.complexWithHeads E).pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
  read_rule at hc hF ⊢
  let q := fun v : ℂ => I.ext.fn "f" [v] * (I.ext.fn "g" [v])⁻¹
  have hq : ∀ v, q v = q t := by
    have h := (hcst _ _).1 hc.2
    exact fun v => by simpa [q, I, toInt?_neg_one] using (h v t).2
  have df := rd.near (f := "f") (hF.mono fun _ hv => by tauto)
  have dg := rd.near (f := "g") (hF.mono fun _ hv => by tauto)
  have hn : ∀ᶠ v in 𝓝 t, I.ext.fn "f" [v] ≠ 0 ∧ I.ext.fn "g" [v] ≠ 0 :=
    hF.mono fun _ hv => by simpa using hv.2.2
  obtain ⟨f0, g0⟩ := hn.self_of_nhds
  have dq := df.self_of_nhds.fun_mul (dg.self_of_nhds.fun_inv g0)
  have dq0 := dq.unique ((hasDerivAt_const t (q t)).congr_of_eventuallyEq (.of_forall hq))
  refine ⟨fun _ => I.ln (q t), 0, hasDerivAt_const t _, ?_, (hF.and hn).mono fun v hv => ?_⟩
  · field_simp at dq0
    have num := (div_eq_zero_iff.mp dq0).resolve_right (pow_ne_zero 2 g0)
    simp only [toInt?_neg_one, zpow_neg_one, neg_mul, one_mul]
    rw [num, zero_mul]
  · obtain ⟨hf, fn, gn⟩ := hv
    exact ⟨⟨by tauto, mul_ne_zero fn (inv_ne_zero gn)⟩, congrArg I.ln (hq v)⟩

end OSR.Rubi
