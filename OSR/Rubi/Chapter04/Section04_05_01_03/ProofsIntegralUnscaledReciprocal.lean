module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_03.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralReciprocalProducts
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Integral powers at cuts of scaled reciprocal trig functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The reciprocal target is defined everywhere at integral order on the source domain. -/
def rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder : CalculusRule :=
  { rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder"
    offCutComplex := []
    conditions := [.int (.var "p"), .int (.fn "k" (.args [.var "p"]))] }

noncomputable def rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder.heads rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder] at hc
  obtain ⟨⟨j, hj⟩, dk, l, hl⟩ := hc
  have eqe : env "p" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "p"] = ((j - l : ℤ) : ℂ) := by
    rw [hl, hj]
    push_cast
    ring
  have near := hN.mono fun x hF => by
    slope_values [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder] at hF
    slope_values [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    let g := env "g"
    let u := g * I.fn .sec z
    let w := I.cos z
    have hd : P.powDefined u (env "p") := hF.1.2
    have hg := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hs : I.cos z ≠ 0 := L.fn.sec_ne _ (by grind)
    have he : u * w = g := by
      dsimp only [u, w]
      rw [L.fn.sec_eq]
      dsimp only [I] at *
      ring_nf
      simp [mul_inv_cancel₀, hs]
    have key := L.integral_reciprocal_product hd hg he
    have hp := key j
    have he := key (j - l)
    have hK := (key l).2.2.1
    have fac : P.pow g ((l : ℤ) : ℂ) * P.pow u ((j - l : ℤ) : ℂ) *
        P.pow w ((j - l : ℤ) : ℂ) = P.pow g ((j : ℤ) : ℂ) := by
      rw [mul_assoc, he.2.2.2, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, ← zpow_add₀ hg]
      congr 1
      ring
    dsimp only [u, w, g, z, I, P] at hp he hK fac
    exact And.intro hF (And.intro hg (And.intro hp.2.1 (And.intro (L.pow_ne hp.2.1)
      (And.intro he.1 (And.intro he.2.1 (And.intro hK (And.intro hp.2.2.2 fac)))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder]
  slope_values [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts]
  obtain ⟨hF, hg, dw, hw, du', dw', dg, ep, fac⟩ := near.self_of_nhds
  simp only [eqe]
  simp only [hl]
  simp only [hj] at dk ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (P.pow (env "g") ((j : ℤ) : ℂ))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, h⟩ => by
        linear_combination h)
  · rw [fac]
    rw [← ep]
    field_simp


noncomputable def integralUnscaledReciprocalSample (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) - (Real.pi : ℂ) / 4 else 1

open Filter Topology in
theorem rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder_instance :
    IntegralCutPointInstance rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex.head! integralUnscaledReciprocalSample 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingIntegralReciprocalOrder, rubi04_05_01_03Rule009SecPowerTimesPowerOfLinearInCscRewritingAwayFromBranchCuts]
  all_goals norm_num [integralUnscaledReciprocalSample, intValue?_eq_some_iff, -Filter.eventually_and]
  all_goals try exact ⟨1, by norm_num⟩
  · simp only [← Filter.eventually_and]
    have hn : Tendsto (fun x : ℂ => -x) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_neg (x := (0 : ℂ))).tendsto
    have H := hn.eventually reciprocal_trig_sample_near
    filter_upwards [H] with x ⟨hs, hc, _, _, hsec, _, _, _, _, hp, _⟩
    rw [show (Real.pi : ℂ) - (Real.pi : ℂ) / 4 + x = Real.pi - (Real.pi / 4 + -x) by ring]
    simp only [ComplexFunctions.sec, ComplexFunctions.csc, Complex.cos_pi_sub, Complex.sin_pi_sub,
      one_div, inv_neg] at hsec hp ⊢
    repeat' apply And.intro
    all_goals first | exact hs | exact neg_ne_zero.mpr hc |
      exact Or.inr ⟨by simpa using neg_ne_zero.mpr hsec, ⟨1, Int.cast_one.symm⟩⟩ |
      exact Or.inr ⟨hp, ⟨1, Int.cast_one.symm⟩⟩
  · rw [Complex.cos_pi_sub, reciprocal_sample_cos]
    norm_num
    positivity

end OSR.Rubi
