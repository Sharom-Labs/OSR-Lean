module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedOffCutFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegralReciprocalProducts
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Integral powers at cuts of scaled reciprocal trig functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The reciprocal target is defined everywhere at integral order on the source domain. -/
def rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder : CalculusRule :=
  { rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts with
    id := "integration.rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder"
    offCutComplex := []
    conditions := [.int (.var "n"), .int (.fn "k" (.args [.var "n"]))] }

noncomputable def rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder.heads rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder] at hc
  obtain ⟨⟨j, hj⟩, dk, l, hl⟩ := hc
  have eqe : env "n" + -1 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "n"] = ((j - l : ℤ) : ℂ) := by
    rw [hl, hj]
    push_cast
    ring
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder] at hF
    slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    let g := env "a" * env "b"
    let u := env "b" * I.fn .csc z
    let w := env "a" * I.sin z
    have hd : P.powDefined u (env "n") := hF.2.2
    have hg := mul_ne_zero (left_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1))
      (left_ne_zero_of_mul (L.pow.ne_zero _ _ hd))
    have hs : I.sin z ≠ 0 := L.fn.csc_ne _ (by grind)
    have he : u * w = g := by
      dsimp only [u, w, g]
      rw [L.fn.csc_eq]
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
    have dh := L.pow_exponent_split (k := j) (u := w) (p := env "m") (e := env "m" + -1 * ↑j) rfl hF.1
    have eq := hp.2.2.2
    rw [L.pow.pow_int w j] at eq
    have val : P.pow g (j : ℂ) * P.pow w (env "m" + -1 * ↑j) = P.pow w (env "m") * P.pow u ↑j := by
      rw [← eq, dh.2]
      ring
    dsimp only [u, w, g, z, I, P] at he hK fac dh val
    exact And.intro hF (And.intro dh.1 (And.intro he.1 (And.intro he.2.1
      (And.intro hK (And.intro val fac)))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder]
  slope_values [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts]
  obtain ⟨hF, dw, du', dw', dg, eq, fac⟩ := near.self_of_nhds
  simp only [eqe]
  simp only [hl]
  simp only [hj] at dk ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (P.pow (env "a" * env "b") ((j : ℤ) : ℂ))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, h⟩ => by
        linear_combination h)
  · rw [mul_right_comm] at fac
    rw [fac, eq]


noncomputable def integralSinCscReciprocalSample (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) / 4 else if s = "a" then -1 else 1

theorem rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder_instance :
    IntegralCutPointInstance rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts.offCutComplex.head! integralSinCscReciprocalSample 0 := by
  reciprocal_trig_sample [rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingIntegralReciprocalOrder, rubi04_01_00_01Rule030SinPowerTimesCscPowerRewritingAwayFromBranchCuts, integralSinCscReciprocalSample]

end OSR.Rubi
