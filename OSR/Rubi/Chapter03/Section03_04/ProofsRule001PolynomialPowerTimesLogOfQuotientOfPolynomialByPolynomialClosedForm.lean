module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.ProofsRules001To034OfPowerOfLinearInLogOfBinomialPowerAndXPowerBySubstitution
public import OSR.Rubi.Chapter03.Section03_04.StatedRules001To038AndUnreleasedRule039
public import OSR.Toolkit.BranchCutPolyLog
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_04.ProofsRules001To034OfPowerOfLinearInLogOfBinomialPowerAndXPowerBySubstitution
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.4: `Li₂(1 - p/q)`, off the branch cut of the logarithm over ℂ (core v2 layout, docs/core-v2.md)

The conditions are on `u + 0 (...)^(-1)`, which is `u` where the integrand has a value. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 3.4 #30 over ℂ, off the branch cut of `ln(p/q)`, where `p/q` is not constant. -/
def rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction : CalculusRule := {rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm with
  id := rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.id ++ "NonconstantFunction"
  conditions := rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.conditions ++ predicateConditionsOnFunctions [Heads.nonconstantSymbol]
    [((.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1)))),
        (.pow (.app2 .mul (.fn "p" (.args [(.var "x")])) (.fn "q" (.args [(.var "x")]))) (.int (-1))))]
  offCutComplex := [(.app2 .mul (.fn "p" (.args [(.var "x")])) (.pow (.fn "q" (.args [(.var "x")])) (.int (-1))))]}

noncomputable def rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads : List HeadSemantics := [Heads.isPolynomial, OSR.Heads.polyLog, OSR.Heads.derivative, OSR.Heads.agree, OSR.Heads.nonconstant]

theorem rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads
    rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads, Heads.isPolynomial, Heads.polyLog, Heads.derivative, Heads.agree, Heads.nonconstant, Heads.nonconstantSymbol])
    (fun E hE => by
      have K := PowerDerivativeLaws.complexWithHeads E
      have dn := nonconstantHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads]) hE
      have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads]) hE
      have ha := agreeHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads]) hE
      have hpoly : ∀ f, (FieldInterpretation.complex.withHeadInterpretation E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
        fun f => hE Heads.isPolynomial (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads]) _ rfl [f] []
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hc t ht e he => ?_
      simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction, rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm, predicateConditionsOnFunctions, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, evalBodies, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, K.pow_neg_one, dn _, hD.val, hD.dom, ha _ _, hpoly] at hc ht he
      obtain ⟨-, -, ⟨-, pp, hp⟩, ⟨-, pq, hq⟩, -, -, -, nu⟩ := hc
      obtain ⟨-, ⟨dp, dq, q0⟩, u0⟩ := ht
      have q0 := q0.mono fun v h => h.elim id (K.ne_zero _ _)
      have u0 := u0.mono fun v (h : _ ≠ 0) => h
      have p0 := u0.mono fun v h => left_ne_zero_of_mul h
      have Du : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "p" [v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "q" [v])⁻¹) v := by
        filter_upwards [q0] with v hv
        have hp' : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "p" [v] = pp.eval v := fun v => (hp v).2
        have hq' : ∀ v, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "q" [v] = pq.eval v := fun v => (hq v).2
        simp only [hp', hq'] at hv ⊢
        exact (Polynomial.differentiableAt pp).fun_mul ((Polynomial.differentiableAt pq).fun_inv hv)
      have Nu := Filter.not_eventually.2 (nu t dp dq q0 dp dq p0 q0)
      subst he
      exact ⟨(dp.and (dq.and q0)).mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, h],
          (HasNonzeroDerivativeNear.of_not_eventually_const Du Nu).congr fun v => by simp [evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one]⟩)
    fun E hE => antiderivativeHoldsForAllExponents_append_conditions (rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow
      (PolyLogDerivativeLaws.complex_away_from_log_cut (hE.of_single_head (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads])))
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads]) hE).complex_away_from_log_cut
      (agreeHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads]) hE).complex_away_from_log_cut
      (fun f => hE Heads.isPolynomial (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction.heads]) _ rfl [f] [])
      (fun z hz => ⟨(hasDerivAt_ln_complexAwayFromLogCut_and_one_sub_mem_polyLogPlane z hz).1, (hasDerivAt_ln_complexAwayFromLogCut_and_one_sub_mem_polyLogPlane z hz).2.1⟩)
      (Heads.differentiableAt_complexPolyLog 2 (.inr (by simp))))

/-- What the condition of `rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedFormNonconstantFunction` leaves out: where `p/q` is constant around a point, the
integrand of RUBI 3.4 #30 is 0 there, by the condition on `k`. -/
theorem rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm_integrand_eq_zero_of_constant_quotient {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads)
    {env : String → ℂ} {t : ℂ}
    (hcs : ∀ c ∈ rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.body)
    (hc : ∀ᶠ v in 𝓝 t, E.fn "p" [v] * (E.fn "q" [v])⁻¹ = E.fn "p" [t] * (E.fn "q" [t])⁻¹) :
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" t)
      rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.body = 0 := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hD := derivativeHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) hE
  have ha := agreeHeadHasItsMeaning_complex (by simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm.heads]) hE
  simp [rubi03_04Rule001PolynomialPowerTimesLogOfQuotientOfPolynomialByPolynomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, K.pow_neg_one, hD.val,
    hD.dom, ha _ _, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers] at hcs hF ⊢
  generalize env "m" = m at *
  obtain ⟨⟨n, hn⟩, -, -, -, ⟨⟨-, hk, -⟩, hag⟩, m0⟩ := hcs
  obtain ⟨⟨hP, hPm⟩, ⟨hp1, hq1, hq2⟩, hL⟩ := hF
  have hq3 := hq2.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one hv
  obtain rfl : m = n := ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hn
  have hd := (hasDerivAt_const t (E.fn "p" [t] * (E.fn "q" [t])⁻¹)).congr_of_eventuallyEq hc
  have hag := hag t
  have hag := hag hP.self_of_nhds hPm.self_of_nhds
    hp1.self_of_nhds hq1.self_of_nhds hq2.self_of_nhds hk t hp1.self_of_nhds hq1.self_of_nhds
    hq3.self_of_nhds hp1 hq1 hq3 hd.differentiableAt
  rw [K.pow_int] at hag ⊢
  have hag := hag.trans ((congrArg (E.fn "k" [(n : ℂ)] * ·) hd.deriv).trans (mul_zero _))
  refine (mul_eq_zero.1 hag).imp_right fun h => ?_
  have h : 1 + -(E.fn "p" [t] * (E.fn "q" [t])⁻¹) = 0 := h
  have h1 : E.fn "p" [t] * (E.fn "q" [t])⁻¹ = 1 := by
    linear_combination -h
  exact (congrArg Complex.log h1).trans Complex.log_one

end

end OSR.Rubi
