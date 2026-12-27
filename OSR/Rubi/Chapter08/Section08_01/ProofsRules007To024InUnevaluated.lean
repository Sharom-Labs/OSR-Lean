module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_01.StatedRules001To024OfPowersOfErfErfcAndErfi
public import OSR.Toolkit.ErrorIntegrals
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 8.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi08_01Rule007ErfPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule007ErfPowerUnevaluated.heads rubi08_01Rule007ErfPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule007ErfPowerUnevaluated.heads, Heads.erf], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule007ErfPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule007ErfPowerUnevaluated.heads rubi08_01Rule007ErfPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule007ErfPowerUnevaluated.heads, Heads.erf], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule008ErfcPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule008ErfcPowerUnevaluated.heads rubi08_01Rule008ErfcPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule008ErfcPowerUnevaluated.heads, Heads.erfc], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule008ErfcPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule008ErfcPowerUnevaluated.heads rubi08_01Rule008ErfcPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule008ErfcPowerUnevaluated.heads, Heads.erfc], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule009ErfiPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule009ErfiPowerUnevaluated.heads rubi08_01Rule009ErfiPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule009ErfiPowerUnevaluated.heads, Heads.erfi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule009ErfiPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule009ErfiPowerUnevaluated.heads rubi08_01Rule009ErfiPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule009ErfiPowerUnevaluated.heads, Heads.erfi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated.heads rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated.heads, Heads.erf], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated.heads rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule022LinearPowerTimesErfPowerUnevaluated.heads, Heads.erf], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated.heads rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated.heads, Heads.erfc], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated.heads rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule023LinearPowerTimesErfcPowerUnevaluated.heads, Heads.erfc], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated.heads rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated.heads, Heads.erfi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated.heads rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule024LinearPowerTimesErfiPowerUnevaluated.heads, Heads.erfi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi08_01Rule011ErfcOverXReduction_holds_of_laws [CharZero 𝕜] {G Gc : 𝕜 → 𝕜} {Off : 𝕜 → Prop}
    (hP : ∀ u, P.powDefined u (1 / 2) ↔ Off u) (K : PowerDerivativeLaws I P) (hG : ErfHeadHasItsMeaning I G)
    (hGc : ErfcHeadHasItsMeaning I Gc) (hsum : ∀ z, Gc z = 1 - G z)
    (hln : ∀ z, Off z → I.lnDefined z ∧ HasDerivAt I.ln z⁻¹ z) :
    ReductionHoldsForAllExponents I P "x" rubi08_01Rule011ErfcOverXReduction.conditions (undefinedOnBranchCutsOf rubi08_01Rule011ErfcOverXReduction.body [.var "x"]) rubi08_01Rule011ErfcOverXReduction.result
      rubi08_01Rule011ErfcOverXReduction.integrals := by
  refine reductionHoldsForAllExponents_undefinedOnBranchCutsOf hP fun env hcs t hF => ?_
  have hx : ∀ᶠ v in 𝓝 t, Off v := hF.mono fun v hv => by
    simpa [evalWithPowers] using (hv.2 _ (List.mem_singleton.2 rfl)).2
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hF.mono fun v hv => by
    have h := hv.1
    simp [rubi08_01Rule011ErfcOverXReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hGc.dom, K.pow_neg_one] at h
    exact K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  refine ⟨?_, fun Φ hΦ => ⟨hx.mono fun v hv => ?_, ?_⟩⟩
  · simp only [rubi08_01Rule011ErfcOverXReduction, List.mem_singleton, forall_eq]
    exact hx0.mono fun v hv => by
      simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hG.dom, hv]
  · simp [rubi08_01Rule011ErfcOverXReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, (hln _ hv).1]
  · have h1 := hΦ _ (List.mem_singleton.2 rfl)
    refine (((hln _ hx.self_of_nhds).2.fun_add (h1.const_mul (-1))).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun v => ?_)
    · simp [rubi08_01Rule011ErfcOverXReduction, evalWithPowers, evalArgumentsWithPowers, hG.head, hGc.head, hsum, K.pow_neg_one]
      ring
    · simp [rubi08_01Rule011ErfcOverXReduction, evalWithPowers, assignmentWithIntegralValues]

theorem rubi08_01Rule011ErfcOverXReduction_branch_cuts_cover_real (E : HeadInterpretation ℝ) (hE : E.Admits HeadSemantics.real rubi08_01Rule011ErfcOverXReduction.heads) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi08_01Rule011ErfcOverXReduction.conditions rubi08_01Rule011ErfcOverXReduction.body
      [.var "x"] := by
  intro env _ _
  refine ⟨1, (lt_mem_nhds one_pos).mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩⟩
  · simp [rubi08_01Rule011ErfcOverXReduction, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule011ErfcOverXReduction.heads]) hE).dom, (ne_of_gt hv : v ≠ 0)]
  · simpa [DefinedWithPowers, evalWithPowers] using hv

theorem rubi08_01Rule011ErfcOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule011ErfcOverXReduction.heads rubi08_01Rule011ErfcOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule011ErfcOverXReduction.heads, Heads.erf, Heads.erfc], fun E hE => ⟨rubi08_01Rule011ErfcOverXReduction_branch_cuts_cover_real E hE,
    rubi08_01Rule011ErfcOverXReduction_holds_of_laws pow_half_defined_iff_pos_real (PowerDerivativeLaws.realWithHeads E) (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule011ErfcOverXReduction.heads]) hE)
      (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule011ErfcOverXReduction.heads]) hE) (fun _ => rfl)
      fun _ hz => ⟨hz, Real.hasDerivAt_log hz.ne'⟩⟩⟩

theorem rubi08_01Rule011ErfcOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule011ErfcOverXReduction.heads rubi08_01Rule011ErfcOverXReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule011ErfcOverXReduction.heads, Heads.erf, Heads.erfc], fun E hE =>
    ⟨branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env _ t _ e he => by
      obtain rfl := List.mem_singleton.1 he
      exact (HasNonzeroDerivativeNear.var t).congr fun v => by simp [rubi08_01Rule011ErfcOverXReduction, evalWithPowers],
    rubi08_01Rule011ErfcOverXReduction_holds_of_laws complex_power_half_defined_iff_mem_slitPlane (PowerDerivativeLaws.complexWithHeads E)
      (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule011ErfcOverXReduction.heads]) hE) (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule011ErfcOverXReduction.heads]) hE)
      (fun _ => rfl) fun _ hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩⟩⟩

end

end OSR.Rubi
