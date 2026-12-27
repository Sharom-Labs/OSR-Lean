module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_03.ProofsAffineWeightedDescendingLogPower
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules006To018
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Use the logarithm of the affine denominator directly -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm : CalculusRule := { rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction with
    id := "integration.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm"
    conditions := [.ne (.var "e") (.int 0), affineLogReductionChart]
    offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))), affineLogReductionArgument]
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1"))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "x") (.int (-1)))))] }

def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.heads : List HeadSemantics := []

def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm : CalculusRule := { rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm with
    id := "integration.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm"
    legacyId := rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopy.legacyId
    provenance := rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopy.provenance }

def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.heads : List HeadSemantics := []

def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm : CalculusRule := { rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealForm with
    id := "integration.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm"
    conditions := [.ne (.var "e") (.int 0)]
    offCutComplex := []
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1"))))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "x") (.int (-1)))))] }

def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm.heads : List HeadSemantics := []

def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealFormWithAffineLogarithm : CalculusRule := { rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm with
    id := "integration.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealFormWithAffineLogarithm"
    legacyId := rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealForm.legacyId
    provenance := rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealForm.provenance }

def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealFormWithAffineLogarithm.heads : List HeadSemantics := []

private theorem affine_log_cuts_thin (E : HeadInterpretation ℂ) :
    let r := rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.offCutComplex := by
  dsimp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction]
  refine branchCutsAreThin_cons ?_ ?_
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF a ha => ?_
    obtain rfl := List.mem_singleton.1 ha
    have hn : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") :=
      hF.mono fun _ h => h.1.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed])
    have harg : ∀ᶠ v in 𝓝 t, (env "c" * v ^ env "n") ≠ 0 := hF.mono fun _ h => h.1.1.2.2.2
    have hc0 := hc affineLogReductionChart (by simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm])
    simp [affineLogReductionChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Expr.closed] at hc0
    refine ⟨hn.mono fun _ hp => ⟨trivial, trivial, trivial, Or.inr hp⟩, ?_⟩
    have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) affineLogReductionArgument = env "c" * v ^ env "n" := by
      intro v
      simp [affineLogReductionArgument, evalWithPowers, PowerExtension.complexWithHeads]
    by_cases hN : env "n" = 0
    · have hs : env "c" ∈ Complex.slitPlane := by
        rcases hc0.resolve_left (not_not_intro hN) with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
        · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
        · exact hs
        · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim
      exact Or.inr (.of_forall fun v => by simpa [heval, hN] using hs)
    · exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul (left_ne_zero_of_mul harg.self_of_nhds)).congr heval)
  · refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF a ha => ?_
    obtain rfl := List.mem_singleton.1 ha
    have he := hc _ (by simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm] : (.ne (.var "e") (.int 0) : Condition) ∈ _)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at he
    refine ⟨.of_forall fun v => by simp [DefinedWithPowers], Or.inl (?_ : HasNonzeroDerivativeNear t _)⟩
    exact (((HasNonzeroDerivativeNear.var t).const_mul he).const_add (env "d")).congr fun v => by
      simp [evalWithPowers, add_comm]

theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm_holds_off_all_cuts : rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.HoldsOffAllCutsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.heads .complex :=
  holdsOffAllCutsWithHeads_awayFromBranchCuts_result_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.heads])
    (fun E _ => affine_log_cuts_thin E) fun E _ env hcs t hF hD => by
    have K := (InterpretationLaws.complex_away_from_log_cut E).pow
    have L := LogDerivativeLaws.complex_away_from_log_cut E
    simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReduction, affineLogReductionArgument, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    obtain ⟨he, -⟩ := hcs
    refine ⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1.1)⟩,
      fun Φ hΦ => ⟨(hF.and hD).mono fun v h => ⟨⟨h.2.1, h.1.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.1.2
    · have h := (hF.and hD).self_of_nhds
      have h0 := ne_zero_of_or K h.1.2
      have ht := K.ne_zero _ _ h.1.1.1.1
      have hY : HasDerivAt (fun v => d + e * v) e t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul e).const_add d
      have hl := L.ln _ h.2.1
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1.1 h.1.1.1.2) h.1.1.2 hΦ (by ring)) (fun v => by ring) ?_
      field_simp

open OSR.Calculus in
/-- `rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithmWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.withConstantsOffCut with id := "integration.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithmWithConstantsOffCut" }

/-- The heads of `rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithmWithConstantsOffCut`. -/
noncomputable def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithmWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.heads

theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithmWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithmWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithmWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm.heads]) rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm_holds_off_all_cuts

theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm_holds_real : rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm.HoldsForAllExponentsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm.heads], fun E _ env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have L := LogDerivativeLaws.real_with_heads E
    simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm, rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one, -eventually_and, -mul_inv_rev] at hcs hF ⊢
    simp only [abs_defined_real, ln_abs_real, ln_defined_abs_real, true_and, and_true] at hcs hF ⊢
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
      env "p" = p at *
    have he := hcs
    refine ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1.1, ?_⟩, .inl (K.ne_zero _ _ h.1.1.1)⟩,
      fun Φ hΦ => ⟨hF.mono fun v h => ⟨⟨ne_zero_of_or K h.2, h.1⟩, .inl he⟩, ?_⟩⟩
    · simpa using K.shift_defined _ _ (-1) h.1.2
    · have h := hF.self_of_nhds
      have h0 := ne_zero_of_or K h.2
      have ht := K.ne_zero _ _ h.1.1.1
      have hY : HasDerivAt (fun v => d + e * v) e t := by
        simpa only [mul_one] using ((hasDerivAt_id' t).const_mul e).const_add d
      have hl := Real.hasDerivAt_log h0
      refine hasDerivAt_congr_of_forall_eq (hasDerivAt_ln_mul_pow_add_remaining_integral K (A := e⁻¹) (B := -(b * n * p * e⁻¹)) hl hY
        (deriv_add_ln_pow K L a b h.1.1.1 h.1.1.2) h.1.2 hΦ (by ring)) (fun v => by ring) ?_
      field_simp⟩

theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm_holds_off_all_cuts :
    rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.HoldsOffAllCutsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.heads .complex :=
  rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionWithAffineLogarithm_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithmWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.withConstantsOffCut with id := "integration.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithmWithConstantsOffCut" }

/-- The heads of `rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithmWithConstantsOffCut`. -/
noncomputable def rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithmWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.heads

theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithmWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithmWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithmWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm.heads]) rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyWithAffineLogarithm_holds_off_all_cuts

theorem rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealFormWithAffineLogarithm_holds_real :
    rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealFormWithAffineLogarithm.HoldsForAllExponentsWithHeads rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionListCopyRealFormWithAffineLogarithm.heads .real :=
  rubi03_01_03Rule007PowerOfLinearInLogOfXPowerOverLinearReductionRealFormWithAffineLogarithm_holds_real

end OSR.Rubi
