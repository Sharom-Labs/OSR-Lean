module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralScaledReciprocal
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Integral powers at cuts of scaled reciprocal trig functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The reciprocal target is defined everywhere at integral order on the source domain. -/
def rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder : CalculusRule :=
  { rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder"
    offCutComplex := []
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))] }

noncomputable def rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder.heads rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder] at hc
  obtain ⟨⟨j, hj⟩, dk, l, hl⟩ := hc
  have eqe : env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"] = ((j - l : ℤ) : ℂ) := by
    rw [hl, hj]
    push_cast
    ring
  have eqk : 2 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"] = ((2 * l : ℤ) : ℂ) := by rw [hl]; push_cast; rfl
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder] at hF
    slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    let g := env "g"
    let u := g * I.fn .csc z
    let w := g * I.sin z
    have hd : P.powDefined u (env "p") := hF.1.1.2
    have hg := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hs : I.sin z ≠ 0 := L.fn.csc_ne _ (by grind)
    have he : u * w = g ^ 2 := by
      dsimp only [u, w]
      rw [L.fn.csc_eq]
      dsimp only [I] at *
      ring_nf
      simp [mul_inv_cancel₀, hs]
    have key := L.integral_scaled_reciprocal hd hg he
    have hp := key.2 j
    have he := key.2 (j - l)
    have hK := (key.2 l).2.2.1
    have fac : P.pow g ((2 * l : ℤ) : ℂ) * P.pow w ((j - l : ℤ) : ℂ) *
        P.pow u ((j - l : ℤ) : ℂ) = P.pow g ((2 * j : ℤ) : ℂ) := by
      rw [mul_right_comm, mul_assoc, he.2.2.2, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, ← zpow_add₀ hg]
      congr 1
      ring
    dsimp only [u, w, g, z, I, P] at hp he hK fac
    exact And.intro hF (And.intro hg (And.intro hp.2.1 (And.intro (L.pow_ne hp.2.1)
      (And.intro he.1 (And.intro he.2.1 (And.intro hK (And.intro hp.2.2.2 fac)))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder]
  slope_values [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingAwayFromBranchCuts]
  obtain ⟨hF, hg, dw, hw, du', dw', dg, ep, fac⟩ := near.self_of_nhds
  simp only [eqe, eqk]
  simp only [hj] at dk ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (P.pow (env "g") ((2 * j : ℤ) : ℂ))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, h⟩ => by
        linear_combination h)
  · rw [fac]
    rw [← ep]
    field_simp


noncomputable def integralScaledReciprocalSample04010202Rule097 (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) / 4 else if s = "g" then -1 else 1

theorem rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder_instance :
    IntegralCutPointInstance rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingAwayFromBranchCuts.offCutComplex.head! integralScaledReciprocalSample04010202Rule097 0 := by
  reciprocal_trig_sample [rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingIntegralReciprocalOrder, rubi04_01_02_02Rule097CscPowerTimesTwoPowersOfLinearInCosRewritingAwayFromBranchCuts, integralScaledReciprocalSample04010202Rule097]

/-- The reciprocal target is defined everywhere at integral order on the source domain. -/
def rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder : CalculusRule :=
  { rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder"
    offCutComplex := []
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))] }

noncomputable def rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder.heads rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder] at hc
  obtain ⟨⟨j, hj⟩, dk, l, hl⟩ := hc
  have eqe : env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"] = ((j - l : ℤ) : ℂ) := by
    rw [hl, hj]
    push_cast
    ring
  have eqk : 2 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"] = ((2 * l : ℤ) : ℂ) := by rw [hl]; push_cast; rfl
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder] at hF
    slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    let g := env "g"
    let u := g * I.fn .sec z
    let w := g * I.cos z
    have hd : P.powDefined u (env "p") := hF.1.1.2
    have hg := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hs : I.cos z ≠ 0 := L.fn.sec_ne _ (by grind)
    have he : u * w = g ^ 2 := by
      dsimp only [u, w]
      rw [L.fn.sec_eq]
      dsimp only [I] at *
      ring_nf
      simp [mul_inv_cancel₀, hs]
    have key := L.integral_scaled_reciprocal hd hg he
    have hp := key.2 j
    have he := key.2 (j - l)
    have hK := (key.2 l).2.2.1
    have fac : P.pow g ((2 * l : ℤ) : ℂ) * P.pow w ((j - l : ℤ) : ℂ) *
        P.pow u ((j - l : ℤ) : ℂ) = P.pow g ((2 * j : ℤ) : ℂ) := by
      rw [mul_right_comm, mul_assoc, he.2.2.2, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, ← zpow_add₀ hg]
      congr 1
      ring
    dsimp only [u, w, g, z, I, P] at hp he hK fac
    exact And.intro hF (And.intro hg (And.intro hp.2.1 (And.intro (L.pow_ne hp.2.1)
      (And.intro he.1 (And.intro he.2.1 (And.intro hK (And.intro hp.2.2.2 fac)))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder]
  slope_values [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts]
  obtain ⟨hF, hg, dw, hw, du', dw', dg, ep, fac⟩ := near.self_of_nhds
  simp only [eqe, eqk]
  simp only [hj] at dk ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (P.pow (env "g") ((2 * j : ℤ) : ℂ))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, h⟩ => by
        linear_combination h)
  · rw [fac]
    rw [← ep]
    field_simp


noncomputable def integralScaledReciprocalSample04010202Rule096 (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) / 4 else if s = "g" then -1 else 1

theorem rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder_instance :
    IntegralCutPointInstance rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts.offCutComplex.head! integralScaledReciprocalSample04010202Rule096 0 := by
  reciprocal_trig_sample [rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingIntegralReciprocalOrder, rubi04_01_02_02Rule096SecPowerTimesTwoPowersOfLinearInSinRewritingAwayFromBranchCuts, integralScaledReciprocalSample04010202Rule096]

end OSR.Rubi
