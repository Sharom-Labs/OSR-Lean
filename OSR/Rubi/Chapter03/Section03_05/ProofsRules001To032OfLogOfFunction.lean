module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PolyLog
public import OSR.Toolkit.ReductionDerivative
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter03.Section03_05.ProofsAgainstMovingLogarithmsByParts -- shake: keep (export discovers these refutations here)
import OSR.Rubi.Chapter03.Section03_05.ProofsAgainstWrittenDilogarithms -- shake: keep (export discovers these refutations here)
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PolyLogArcs
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.5: proofs (core v2 layout, docs/core-v2.md)

`Li₂(1 - v)` for a function `v` of `x`, over ℝ. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Lis : 𝕜 → 𝕜 → 𝕜} {DLis : Set 𝕜}

/-- RUBI 3.5 #33, in any interpretation with these laws. -/
theorem rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hD : DerivativeHeadHasItsMeaning I)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ 1 - z ∈ DLis ∧ HasDerivAt I.ln z⁻¹ z) :
    AntiderivativeHoldsForAllExponents I P "x" rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.conditions rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.body rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.result := by
  intro env hcs t hF
  simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, pl.head, pl.dom,
    K.pow_neg_one, hD.val, hD.dom, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers] at hcs hF ⊢
  generalize env "q" = q at *
  obtain ⟨⟨⟨-, hd1, hv⟩, -, h1⟩, -, hL⟩ := hF
  have hL' : ∀ᶠ x in 𝓝 t, 1 + -I.ext.fn "v" [x] ∈ DLis := hL.mono fun x h => by
    rw [← sub_eq_add_neg]; exact (hln _ h).2.1
  have h0 : 1 + -I.ext.fn "v" [t] ≠ 0 := h1.self_of_nhds.elim id (K.ne_zero _ _)
  have H := pl.comp (s := 1) (w := fun x => 1 + -I.ext.fn "v" [x])
    (ρ := -deriv (fun v => I.ext.fn "v" [v]) t * (1 + -I.ext.fn "v" [t])⁻¹) hL'.self_of_nhds h0
    ((hv.self_of_nhds.hasDerivAt.fun_neg.const_add 1).congr_deriv (by field_simp))
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "v" [t]) =
    I.ext.fn "v" [t] by ring] at H
  exact ⟨⟨hd1, hL'⟩, (H.const_mul q).congr_deriv (by ring)⟩

/-- RUBI 3.5 #33, over ℝ. -/
theorem rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads, Heads.polyLog, Heads.derivative],
    fun E hE => rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads])))
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule001DerivativeTimesLogOfFunctionOverLinearInFunctionClosedForm.heads]) hE)
      (fun z hz => ⟨(show 0 < z from hz).ne', show 1 - z < 1 from by linarith [show 0 < z from hz],
        Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)⟩

/-- RUBI 3.5 #34, in any interpretation with these laws. -/
theorem rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (pl : PolyLogDerivativeLaws I Lis DLis)
    (hD : DerivativeHeadHasItsMeaning I) (hd : DifferentiableHeadHasItsMeaning I)
    (hln : ∀ z, I.lnDefined z → z ≠ 0 ∧ 1 - z ∈ DLis ∧ HasDerivAt I.ln z⁻¹ z) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.conditions rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.body rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.result rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, assignmentWithIntegralValues, pl.head, pl.dom,
    K.pow_neg_one, hd _, hD.val, hD.dom, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "q" = q at *
  obtain ⟨-, ⟨-, hdu⟩, -⟩ := hcs
  obtain ⟨⟨⟨hu, hlu⟩, hd1, hL⟩, ⟨-, -, hv⟩, -, h1⟩ := hF
  have hL' : ∀ᶠ x in 𝓝 t, 1 + -I.ext.fn "v" [x] ∈ DLis := hL.mono fun x h => by
    rw [← sub_eq_add_neg]; exact (hln _ h).2.1
  have h0 : 1 + -I.ext.fn "v" [t] ≠ 0 := h1.self_of_nhds.elim id (K.ne_zero _ _)
  have H := pl.comp (s := 1) (w := fun x => 1 + -I.ext.fn "v" [x])
    (ρ := -deriv (fun v => I.ext.fn "v" [v]) t * (1 + -I.ext.fn "v" [t])⁻¹) hL'.self_of_nhds h0
    ((hv.self_of_nhds.hasDerivAt.fun_neg.const_add 1).congr_deriv (by field_simp))
  rw [one_add_one_eq_two, pl.one _ hL'.self_of_nhds, show 1 - (1 + -I.ext.fn "v" [t]) =
    I.ext.fn "v" [t] by ring] at H
  have hu' : ∀ᶠ x in 𝓝 t, DifferentiableAt 𝕜 (fun v => I.ext.fn "u" [v]) x :=
    hu.eventually_nhds.mono fun x h => hdu x h
  have hu0 : ∀ᶠ x in 𝓝 t, ¬I.ext.fn "u" [x] = 0 ∨ P.powDefined (I.ext.fn "u" [x]) (-1) :=
    hlu.mono fun x h => .inl (hln _ h).1
  have hu1 : ∃ x, I.ext.fnDefined "u" [x] := ⟨t, hu.self_of_nhds⟩
  have HU := (hln _ hlu.self_of_nhds).2.2.comp t hu'.self_of_nhds.hasDerivAt
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  refine ((((HU.const_mul b).const_add a).const_mul q).fun_mul H |>.fun_add
    (H1.const_mul b).fun_neg).congr_deriv ?_
  simp only [Function.comp_apply]
  ring

/-- RUBI 3.5 #34, over ℝ. -/
theorem rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads, Heads.polyLog, Heads.derivative, Heads.differentiable],
    fun E hE => rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PolyLogDerivativeLaws.real (hE.of_single_head (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads])))
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05Rule002LinearInLogOfFunctionTimesLogOfFunctionTimesDerivativeOverLinearInFunctionReduction.heads]) hE)
      (fun z hz => ⟨(show 0 < z from hz).ne', show 1 - z < 1 from by linarith [show 0 < z from hz],
        Real.hasDerivAt_log (show 0 < z from hz).ne'⟩)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.conditions rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.body rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.result rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow (I.ext.fn "P" [x]
      * (I.ext.fn "Q" [x])⁻¹) p)) (e := (k1 : 𝕜)) (r := (a + b * I.ln (c
      * P.pow (I.ext.fn "P" [x] * (I.ext.fn "Q" [x])⁻¹) p)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  simp only [hp1.2]
  refine ⟨⟨⟨⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, hp1.1⟩, H4, H5, H6⟩, ?_⟩
  ring

theorem rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.heads rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.heads rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting.heads, Heads.isPolynomial], fun E _ => rubi03_05Rule011TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.conditions rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.body rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.result rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, Hg1, -, -, -, -, H1, H2, H3⟩ := hc
  obtain ⟨⟨H4, H5, H6⟩, ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, H12⟩ := hF
  exact ⟨⟨H4, H5, H6⟩, ⟨⟨⟨H7, H8, H9⟩, H10⟩, H11⟩, H12⟩

theorem rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.heads rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.heads rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated.heads, Heads.isPolynomial], fun E _ => rubi03_05Rule012TwoPolynomialPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialUnevaluated_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_05Rule032LogOfFunctionReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule032LogOfFunctionReduction.conditions rubi03_05Rule032LogOfFunctionReduction.body rubi03_05Rule032LogOfFunctionReduction.result rubi03_05Rule032LogOfFunctionReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi03_05Rule032LogOfFunctionReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi03_05Rule032LogOfFunctionReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue,
      assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, ite_true,
    ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
        Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
        Int.cast_ofNat, zero_mul, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm,
    evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedArgumentsWithPowers,
        DefinedWithPowers,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
        or_false] at hc hF hN ⊢
  have hN1 := hN.mono fun _ h => h.1
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at hN1 ((dd _).1 hc.2 x hN1)
  have h0 := lc.ln_ne _ hF.2
  refine ⟨⟨k1, hF.1, h0⟩, ⟨hF, ⟨k2, hN1⟩, FunctionHasDerivativeAt.ln lc hF.2 rfl⟩, ?_⟩
  ring

theorem rubi03_05Rule032LogOfFunctionReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule032LogOfFunctionReduction.heads rubi03_05Rule032LogOfFunctionReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule032LogOfFunctionReduction.heads, Heads.derivative, Heads.differentiable],
    fun E hE => rubi03_05Rule032LogOfFunctionReduction_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule032LogOfFunctionReduction.heads]) hE) (differentiableHeadHasItsMeaning_real (by simp
          [rubi03_05Rule032LogOfFunctionReduction.heads]) hE)⟩

end

end OSR.Rubi
