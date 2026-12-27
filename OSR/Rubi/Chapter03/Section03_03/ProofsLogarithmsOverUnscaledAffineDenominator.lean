module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To013WithPowersOfLinearInLogOfLinear
public import OSR.Rubi.Chapter03.Section03_03.StatedRules004To053
public import OSR.Rubi.Chapter03.Section03_03.StatedRules014To039OfLinearInLogOfLinearTimesXPowersOrLog
public import OSR.Rubi.Chapter03.Section03_03.StatedRules042To057OfTwoFactorsOfLinearInLogOfLinear
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmLinear
import OSR.Toolkit.LogarithmParts
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Use the affine denominator directly in integration by parts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev affinePowerLogArgument : Expr :=
  .app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))

/-- When the logarithm has order zero, its argument is the constant `c`. -/
def affinePowerLogZeroOrderChart : Condition :=
  .or (.ne (.var "n") (.int 0)) (.defined (.pow (.var "c") (.app2 .div (.int 1) (.int 2))))

/-- When the affine slope vanishes, the argument is `c d^n`. -/
def affinePowerLogZeroSlopeChart : Condition :=
  .or (.ne (.var "e") (.int 0)) (.defined (.pow (.app2 .mul (.var "c") (.pow (.var "d") (.var "n")))
    (.app2 .div (.int 1) (.int 2))))

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator : CalculusRule := { rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction with
    id := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator"
    conditions := [.ne (.var "g") (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart]
    offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), affinePowerLogArgument]
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.pow (.var "g") (.int (-1)))) (.var "I1"))))
    integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))] }

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads : List HeadSemantics := []

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator : CalculusRule := { rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator with
    id := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator"
    legacyId := rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy.legacyId
    provenance := rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopy.provenance }

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads : List HeadSemantics := []

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator : CalculusRule := { rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealForm with
    id := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator"
    conditions := [.ne (.var "g") (.int 0)]
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.pow (.var "g") (.int (-1)))) (.var "I1"))))
    integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))] }

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator.heads : List HeadSemantics := []

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator : CalculusRule := { rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator with
    id := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator"
    legacyId := rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.legacyId
    provenance := rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.provenance }

def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator.heads : List HeadSemantics := []

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator : CalculusRule := { rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction with
    id := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator"
    conditions := [.ne (.var "g") (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart]
    offCutComplex := [(.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))), affinePowerLogArgument]
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.var "g") (.int (-1)))) (.var "I1"))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))] }

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads : List HeadSemantics := []

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator : CalculusRule := { rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator with
    id := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator"
    legacyId := rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy.legacyId
    provenance := rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopy.provenance }

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads : List HeadSemantics := []

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator : CalculusRule := { rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealForm with
    id := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator"
    conditions := [.ne (.var "g") (.int 0)]
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.var "g") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.var "g") (.int (-1)))) (.var "I1"))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))] }

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator.heads : List HeadSemantics := []

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator : CalculusRule := { rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator with
    id := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator"
    legacyId := rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.legacyId
    provenance := rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealForm.provenance }

def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator.heads : List HeadSemantics := []

theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator_holds_real : rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator.HoldsForAllExponentsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : f + g * t ≠ 0 := ne_zero_of_or K h.2
    have hS := deriv_add_ln_linear K L a b h.1.1 h.1.2
    refine ⟨hF.mono fun v w => ⟨ne_zero_of_or K w.2, .inl (K.ne_zero _ _ w.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1⟩, .inl hcs⟩, ?_⟩⟩
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n) (w := (d + e * t)⁻¹) hcs hy (Real.hasDerivAt_log hy)
      ((((hasDerivAt_id' t).const_mul g).const_add f).congr_deriv (by field_simp)) (hS.congr_deriv (by ring)) hΦ⟩

theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator_holds_real :
    rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator.HoldsForAllExponentsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator.heads .real :=
  rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator_holds_real

theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator_holds_real : rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator.HoldsForAllExponentsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (PowerExtension.realWithHeads E).powDefined v p → (PowerExtension.realWithHeads E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : f + g * t ≠ 0 := ne_zero_of_or K h.2
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1.1, shift _ w.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨ne_zero_of_or K w.2, w.1⟩, .inl hcs⟩, ?_⟩⟩
    have hS' := hasDerivAt_pow_of_hasDerivAt K hS h.1.2
    have hU := K.ne_zero _ _ h.1.2
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n * p) hcs hy (Real.hasDerivAt_log hy)
      ((((hasDerivAt_id' t).const_mul g).const_add f).congr_deriv (by field_simp)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))⟩

theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator_holds_real :
    rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator.HoldsForAllExponentsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyRealFormWithAffineDenominator.heads .real :=
  rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionRealFormWithAffineDenominator_holds_real

private theorem affine_power_log_cut_thin (E : HeadInterpretation ℂ) {F : Expr} {cs : List Condition}
    (hsub : containsSubterm (.app1 .ln affinePowerLogArgument) F = true)
    (horder : affinePowerLogZeroOrderChart ∈ cs) (hslope : affinePowerLogZeroSlopeChart ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs F [affinePowerLogArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF z hz => ?_
  obtain rfl := List.mem_singleton.1 hz
  have hlog := hF.mono fun v hv => (definedWithPowers_of_containsSubterm F hsub).1 hv
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (env "d" + env "e" * v) (env "n") :=
    hlog.mono fun v hv => hv.1.2.2.2.resolve_left (by simp [Expr.closed])
  have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul hlog.self_of_nhds.2
  have hev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) affinePowerLogArgument =
      env "c" * (env "d" + env "e" * v) ^ env "n" := by
    simp [affinePowerLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  refine ⟨hlog.mono fun v hv => hv.1, ?_⟩
  by_cases hn : env "n" = 0
  · have htest := hc affinePowerLogZeroOrderChart horder
    have hw : (PowerExtension.complexWithHeads E).powDefined (env "c") (1 / 2) := by
      obtain h | h := htest
      · exact ((show env "n" ≠ 0 by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h) hn).elim
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, Expr.closed, evalWithPowers,
          PowerExtension.complexWithHeads, ← one_div] at h ⊢
        rcases h with ⟨k, hk, _⟩ | h | h
        · exact (one_half_ne_int (𝕜 := ℂ) k (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
        · exact Or.inl h
        · exact Or.inr h
    exact .inr (.of_forall fun v => by simpa [hev, hn] using (complex_power_half_defined_iff_mem_slitPlane _).1 hw)
  by_cases he : env "e" = 0
  · have htest := hc affinePowerLogZeroSlopeChart hslope
    have hw : (PowerExtension.complexWithHeads E).powDefined (env "c" * env "d" ^ env "n") (1 / 2) := by
      obtain h | h := htest
      · exact ((show env "e" ≠ 0 by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h) he).elim
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, Expr.closed, evalWithPowers,
          PowerExtension.complexWithHeads, ← one_div] at h ⊢
        rcases h.2 with ⟨k, hk, _⟩ | h' | h'
        · exact (one_half_ne_int (𝕜 := ℂ) k (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
        · exact Or.inl h'
        · exact Or.inr h'
    exact .inr (.of_forall fun v => by simpa [hev, he] using (complex_power_half_defined_iff_mem_slitPlane _).1 hw)
  exact .inl (((((HasNonzeroDerivativeNear.var t).const_mul he).const_add (env "d")).pow hn hd).const_mul hc0 |>.congr hev)

private theorem affine_power_log_cuts_thin (E : HeadInterpretation ℂ) {F : Expr}
    (hsub : containsSubterm (.app1 .ln affinePowerLogArgument) F = true) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" [.ne (.var "g") (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart]
      F [.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")), affinePowerLogArgument] := by
  refine branchCutsAreThin_cons ?_ ?_
  · exact affine_power_log_cut_thin E hsub (by simp) (by simp)
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF z hz => ?_
    obtain rfl := List.mem_singleton.1 hz
    have hg : env "g" ≠ 0 := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
        hc (.ne (.var "g") (.int 0)) (by simp)
    refine ⟨.of_forall fun v => by simp [DefinedWithPowers], .inl ?_⟩
    exact (((HasNonzeroDerivativeNear.var t).const_mul hg).const_add (env "f")).congr fun v => by
      simp [evalWithPowers, add_comm]

theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator_holds_off_all_cuts : rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.HoldsOffAllCutsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads])
    (fun E _ => affine_power_log_cuts_thin E (by decide)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReduction, affinePowerLogArgument, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n at *
    have h := hF.self_of_nhds
    have hy : f + g * t ≠ 0 := ne_zero_of_or K h.1.2
    have hS := deriv_add_ln_linear K L a b h.1.1.1 h.1.1.2
    refine ⟨hF.mono fun v w => ⟨w.2.1, .inl (K.ne_zero _ _ w.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1⟩, .inl hcs.1⟩, ?_⟩⟩
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n) (w := (d + e * t)⁻¹) hcs.1 hy (L.ln _ h.2.1)
      ((((hasDerivAt_id' t).const_mul g).const_add f).congr_deriv (by field_simp)) (hS.congr_deriv (by ring)) hΦ

open OSR.Calculus in
/-- `rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.withConstantsOffCut with id := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads

theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads]) rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator_holds_off_all_cuts

theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator_holds_off_all_cuts :
    rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.HoldsOffAllCutsWithHeads rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads .complex :=
  rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.withConstantsOffCut with id := "integration.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads

theorem rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads]) rubi03_03Rule006LinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator_holds_off_all_cuts

theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator_holds_off_all_cuts : rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.HoldsOffAllCutsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads])
    (fun E _ => affine_power_log_cuts_thin E (by decide)) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator, rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReduction, affinePowerLogArgument, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    replace hF := hF.and hD
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "n" = n, env "p" = p at *
    have h := hF.self_of_nhds
    have shift : ∀ v, (powerAwayFromLogCut E).powDefined v p → (powerAwayFromLogCut E).powDefined v (p + -1) := fun v hv => by
      simpa using K.shift_defined _ _ (-1) hv
    have hy : f + g * t ≠ 0 := ne_zero_of_or K h.1.2
    have hS := deriv_add_ln_linear K L a b h.1.1.1.1 h.1.1.1.2
    refine ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1.1, shift _ w.1.1.2⟩, .inl (K.ne_zero _ _ w.1.1.1.1)⟩, fun Φ hΦ => ⟨hF.mono fun v w => ⟨⟨w.2.1, w.1.1⟩, .inl hcs.1⟩, ?_⟩⟩
    have hS' := hasDerivAt_pow_of_hasDerivAt K hS h.1.1.2
    have hU := K.ne_zero _ _ h.1.1.2
    exact hasDerivAt_ln_mul_sub_remaining_integral (C := b * e * n * p) hcs.1 hy (L.ln _ h.2.1)
      ((((hasDerivAt_id' t).const_mul g).const_add f).congr_deriv (by field_simp)) (hS'.congr_deriv (by
        rw [← sub_eq_add_neg, K.pow_sub_one _ hU]
        ring)) (hΦ.congr_deriv (mul_assoc _ _ _))

open OSR.Calculus in
/-- `rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.withConstantsOffCut with id := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads

theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominatorWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator.heads]) rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator_holds_off_all_cuts

theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator_holds_off_all_cuts :
    rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.HoldsOffAllCutsWithHeads rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads .complex :=
  rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionWithAffineDenominator_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.withConstantsOffCut with id := "integration.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads

theorem rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominatorWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator.heads]) rubi03_03Rule008PowerOfLinearInLogOfLinearPowerOverLinearReductionListCopyWithAffineDenominator_holds_off_all_cuts

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain the divisors of the primitive, not log-slope selectors. -/
def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors : CalculusRule := { rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy with
    id := "integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors"
    conditions := [.ne (.var "q") (.int (-1)), .ne (.var "g") (.int 0)]
    offCutComplex := [] }

def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads : List HeadSemantics := []

private theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.body
        rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨H2, H3⟩ := hc
  obtain ⟨H10, H11, H12⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := q + 1) (r := P.pow (f + g * x) q *
      (f + g * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := f + g * x) (e := q + 1 + -1) (r := P.pow (f + g * x) q) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : g * (q + 1) ≠ 0 := by
    rw [show g * (q + 1) = g * (q + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨hp1.1, (L.pow.ne_zero _ _ H11)⟩, ⟨⟨⟨⟨hp1.1, H11, H12⟩, hn2⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H12 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H12)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H11)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (f + g * x) q = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads],
      fun E _ => rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- A constant affine-power argument must stay off the logarithm cut. -/
def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart : CalculusRule := { rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors with
    id := "integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart"
    conditions := [.ne (.var "q") (.int (-1)), .ne (.var "g") (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart]
    offCutComplex := [affinePowerLogArgument] }

def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads : List HeadSemantics := []

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads])
    (fun E _ => affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart]) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart]))
    fun E _ env hc => rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws
      (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
      env (fun c hm => hc c (by
        simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        tauto))

open OSR.Calculus in
/-- `rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads

theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads]) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_holds_off_all_cuts

/-- Retain the divisors of the primitive, not log-slope selectors. -/
def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors : CalculusRule := { rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy with
    id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors"
    conditions := [.ne (.var "q") (.int (-1)), .ne (.var "g") (.int 0)]
    offCutComplex := [] }

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads : List HeadSemantics := []

private theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.conditions
        rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.body rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.result
        rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "q" = q, env "f" = f, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨H1, H2⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, H14, H15⟩ := hF
  have hp1 := L.shift (v := g * x) (e := q + 1) (r := P.pow (g * x) q * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * x) (e := q + 1 + -1) (r := P.pow (g * x) q) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H14 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : g * (q + 1) ≠ 0 := by
    rw [show g * (q + 1) = g * (q + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, (L.pow.ne_zero _ _ H14)⟩, ⟨hp1.1, H12, H13⟩, (L.pow.ne_zero _ _ H14)⟩, ⟨⟨⟨⟨⟨hn2,
      ⟨hp1.1, hn3⟩, hp1.1, H12, H13⟩, H14, H15⟩, mul_ne_zero (H2) (pow_ne_zero _ (hn3))⟩, hn2⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H13 rfl, fun _ => FunctionHasDerivativeAt.ln lc H15 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H15)
  have hf0 := left_ne_zero_of_mul (lc.ln_ne _ H13)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H14)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H12)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H14)
  generalize P.pow (g * x) q = X1 at *
  generalize P.pow x m = X2 at *
  generalize P.pow (d + e * x) n = X3 at *
  generalize I.ln (f * X2) = X4 at *
  generalize I.ln (c * X3) = X5 at *
  generalize eD1 : q + 1 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads],
      fun E _ => rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Retain the divisors of the primitive, not log-slope selectors. -/
def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors : CalculusRule := { rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction with
    id := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors"
    conditions := [.ne (.var "m") (.int 0)]
    offCutComplex := [] }

def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors.heads : List HeadSemantics := []

private theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors.conditions
        rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors.body rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors.result
        rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors) rfl (by decide) fun
      env hc x hF => ?_
  simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d,
      env "e" = e, env "n" = n at *
  have H2 := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨⟨⟨H8, H9⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨⟨H8, H9⟩, H10, H11⟩, mul_ne_zero (by norm_num)
      (H2)⟩, mul_ne_zero (by norm_num) (H2)⟩, fun _ => FunctionHasDerivativeAt.ln lc H9 rfl,
      fun _ => FunctionHasDerivativeAt.ln lc H11 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H11)
  have hf0 := left_ne_zero_of_mul (lc.ln_ne _ H9)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : P.pow x m ≠ 0 := (L.pow_ne H8)
  have hx3 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx4 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (f * X1) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize eD1 : d + e * x = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors.heads rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors.heads],
      fun E _ => rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Retain the divisors of the primitive, not log-slope selectors. -/
def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors : CalculusRule := { rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy with
    id := "integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors"
    conditions := [.ne (.var "m") (.int (-1))]
    offCutComplex := [] }

def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads : List HeadSemantics := []

private theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.conditions rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.body
        rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.result rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "n" = n, env "f" = f, env "g" = g at *
  have H1 := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e * x)⁻¹) 1
      (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
          pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn2 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, H10, H13⟩, (L.pow.ne_zero _ _ H10)⟩, ⟨⟨⟨⟨⟨hp1.1, H10, H13⟩, H10, H13⟩, hn2⟩,
      hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl, fun _ => FunctionHasDerivativeAt.ln lc H13 rfl⟩, ?_⟩
  have hc0 := left_ne_zero_of_mul (lc.ln_ne _ H11)
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H10)
  have hx2 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize P.pow x m = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors.heads],
      fun E _ => rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- A constant affine-power argument must stay off the logarithm cut. -/
def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart : CalculusRule := { rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors with
    id := "integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart"
    conditions := [.ne (.var "m") (.int (-1)), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart]
    offCutComplex := [affinePowerLogArgument] }

def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads : List HeadSemantics := []

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads])
    (fun E _ => affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart]) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart]))
    fun E _ env hc => rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws
      (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
      env (fun c hm => hc c (by
        simp only [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        tauto))

open OSR.Calculus in
/-- `rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads

theorem rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads]) rubi03_03Rule049XPowerTimesTwoFactorsOfLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_holds_off_all_cuts

abbrev monomialPowerLogArgument : Expr :=
  .app2 .mul (.var "f") (.pow (.var "x") (.var "m"))

/-- When the monomial order vanishes, the logarithm argument is `f`. -/
def monomialPowerLogZeroOrderChart : Condition :=
  .or (.ne (.var "m") (.int 0)) (.defined (.pow (.var "f") (.app2 .div (.int 1) (.int 2))))

private theorem monomial_power_log_cut_thin (E : HeadInterpretation ℂ) {F : Expr} {cs : List Condition}
    (hsub : containsSubterm (.app1 .ln monomialPowerLogArgument) F = true)
    (hchart : (.ne (.var "m") (.int 0) : Condition) ∈ cs ∨ monomialPowerLogZeroOrderChart ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs F [monomialPowerLogArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF z hz => ?_
  obtain rfl := List.mem_singleton.1 hz
  have hlog := hF.mono fun v hv => (definedWithPowers_of_containsSubterm F hsub).1 hv
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "m") :=
    hlog.mono fun v hv => hv.1.2.2.2.resolve_left (by simp [Expr.closed])
  have hf0 : env "f" ≠ 0 := left_ne_zero_of_mul hlog.self_of_nhds.2
  have hev (v : ℂ) : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v) monomialPowerLogArgument =
      env "f" * v ^ env "m" := by
    simp [monomialPowerLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  refine ⟨hlog.mono fun v hv => hv.1, ?_⟩
  by_cases hm : env "m" = 0
  · have hw : (PowerExtension.complexWithHeads E).powDefined (env "f") (1 / 2) := by
      have htest : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) env monomialPowerLogZeroOrderChart := by
        rcases hchart with h | h
        · exact Or.inl (hc _ h)
        · exact hc _ h
      obtain h | h := htest
      · exact ((show env "m" ≠ 0 by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h) hm).elim
      · simp [ConditionHoldsWithPowers, DefinedWithPowers, Expr.closed, evalWithPowers,
          PowerExtension.complexWithHeads, ← one_div] at h ⊢
        rcases h with ⟨k, hk, _⟩ | h | h
        · exact (one_half_ne_int (𝕜 := ℂ) k (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
        · exact Or.inl h
        · exact Or.inr h
    exact .inr (.of_forall fun v => by simpa [hev, hm] using (complex_power_half_defined_iff_mem_slitPlane _).1 hw)
  exact .inl ((((HasNonzeroDerivativeNear.var t).pow hm hd).const_mul hf0).congr hev)

/-- Use the same primitive and list the logarithm cuts, including constant arguments. -/
def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart : CalculusRule := { rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors with
    id := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart"
    conditions := [.ne (.var "m") (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart]
    offCutComplex := [affinePowerLogArgument, monomialPowerLogArgument] }

def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.heads rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.heads])
    (fun E _ => branchCutsAreThin_cons
      (monomial_power_log_cut_thin E (by decide) (Or.inl (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart])))
      (affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart]) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart])))
    fun E _ env hc => rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors_holds_of_laws
      (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
      env (fun c hm => hc c (by
        simp only [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithOnlyPrimitiveDivisors, rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        tauto))

open OSR.Calculus in
/-- `rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.heads

theorem rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart.heads]) rubi03_03Rule037LogOfXPowerTimesLinearInLogOfLinearPowerOverXReductionWithAffineLogarithmChart_holds_off_all_cuts

/-- Use the same primitive and list the logarithm cuts, including constant arguments. -/
def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart : CalculusRule := { rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors with
    id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart"
    conditions := [.ne (.var "q") (.int (-1)), .ne (.var "g") (.int 0), affinePowerLogZeroOrderChart, affinePowerLogZeroSlopeChart, monomialPowerLogZeroOrderChart]
    offCutComplex := [affinePowerLogArgument, monomialPowerLogArgument] }

def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads : List HeadSemantics := []

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads
    rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads])
    (fun E _ => branchCutsAreThin_cons
      (monomial_power_log_cut_thin E (by decide) (Or.inr (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart])))
      (affine_power_log_cut_thin E (by decide) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart]) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart])))
    fun E _ env hc => rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors_holds_of_laws
      (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
      env (fun c hm => hc c (by
        simp only [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithOnlyPrimitiveDivisors, rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
        tauto))

open OSR.Calculus in
/-- `rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.withConstantsOffCut with id := "integration.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut" }

/-- The heads of `rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut`. -/
noncomputable def rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads

theorem rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChartWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart.heads]) rubi03_03Rule038XPowerTimesLogOfXPowerTimesLinearInLogOfLinearPowerReductionListCopyWithAffineLogarithmChart_holds_off_all_cuts

end OSR.Rubi
