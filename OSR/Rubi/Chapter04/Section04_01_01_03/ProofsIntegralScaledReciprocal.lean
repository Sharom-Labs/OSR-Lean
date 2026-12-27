module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_03.StatedOffCutFactor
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
def rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder : CalculusRule :=
  { rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder"
    offCutComplex := []
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))] }

noncomputable def rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder.heads rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder] at hc
  obtain ⟨⟨j, hj⟩, dk, l, hl⟩ := hc
  have eqe : env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"] = ((j - l : ℤ) : ℂ) := by
    rw [hl, hj]
    push_cast
    ring
  have eqk : 2 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"] = ((2 * l : ℤ) : ℂ) := by rw [hl]; push_cast; rfl
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder] at hF
    slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    let g := env "g"
    let u := g * I.fn .cot z
    let w := g * I.tan z
    have hd : P.powDefined u (env "p") := hF.1.2
    have hg := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hr := right_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hs : I.sin z ≠ 0 := L.fn.cot_ne _ (by grind)
    have ht : I.cos z ≠ 0 := by
      intro hh
      exact hr (by rw [L.fn.cot_eq, hh, zero_mul])
    have he : u * w = g ^ 2 := by
      dsimp only [u, w]
      rw [L.fn.cot_eq, L.fn.tan_eq]
      dsimp only [I] at *
      field_simp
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
    exact And.intro (And.intro hF (L.fn.tan_of z ht)) (And.intro hg (And.intro hp.2.1 (And.intro (L.pow_ne hp.2.1)
      (And.intro he.1 (And.intro he.2.1 (And.intro hK (And.intro hp.2.2.2 fac)))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder]
  slope_values [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts]
  obtain ⟨hF, hg, dw, hw, du', dw', dg, ep, fac⟩ := near.self_of_nhds
  simp only [eqe, eqk]
  simp only [hj] at dk ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (P.pow (env "g") ((2 * j : ℤ) : ℂ))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, h⟩ => by
        linear_combination h)
  · rw [mul_right_comm] at fac
    rw [fac]
    rw [← ep]
    field_simp


noncomputable def integralScaledReciprocalSample04010103Rule029 (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) / 4 else if s = "g" then -1 else 1

theorem rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder_instance :
    IntegralCutPointInstance rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts.offCutComplex.head! integralScaledReciprocalSample04010103Rule029 0 := by
  reciprocal_trig_sample [rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingIntegralReciprocalOrder, rubi04_01_01_03Rule029CotPowerTimesPowerOfLinearInSinRewritingAwayFromBranchCuts, integralScaledReciprocalSample04010103Rule029]

end OSR.Rubi
