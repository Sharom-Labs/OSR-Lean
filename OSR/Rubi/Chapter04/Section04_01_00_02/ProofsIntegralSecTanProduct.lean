module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegralReciprocalProducts
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.ReciprocalTrigCutInstances

@[expose] public section

/-! # Integral tangent order in a secant–tangent product -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Integral tangent and combined orders allow all new powers on the source domain. -/
def rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder : CalculusRule :=
  { rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting with
    id := "integration.rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder"
    offCutComplex := []
    conditions := [.int (.var "n"), .int (.app2 .add (.var "m") (.var "n"))] }

noncomputable def rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder.heads rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder] at hc
  obtain ⟨⟨j, hj⟩, ⟨k, hk⟩⟩ := hc
  have em : env "m" = ((k - j : ℤ) : ℂ) := by push_cast; rw [← hk, ← hj]; ring
  have near := hN.mono fun x hF => by
    slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder] at hF
    slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting] at hF
    let q := env "e" + env "f" * x
    let a := env "a"
    let b := env "b"
    let u := a * I.fn .sec q
    let s := b * I.tan q
    let v := I.cos q
    let z := b * I.sin q
    have hu : P.powDefined u (env "m") := hF.1.2
    have hs : P.powDefined s (env "n") := hF.2.2
    have ha := left_ne_zero_of_mul (L.pow.ne_zero _ _ hu)
    have hcos : I.cos q ≠ 0 := L.fn.sec_ne _ hF.1.1
    have hb := left_ne_zero_of_mul (L.pow.ne_zero _ _ hs)
    have htan := right_ne_zero_of_mul (L.pow.ne_zero _ _ hs)
    have hsin : I.sin q ≠ 0 := by
      intro h
      exact htan (by rw [L.fn.tan_eq, h, zero_mul])
    have hz := mul_ne_zero hb hsin
    have eu : u*v = a := by
      dsimp only [u,v]
      rw [L.fn.sec_eq]
      dsimp only [I] at *
      rw [mul_assoc, inv_mul_cancel₀ hcos, mul_one]
    have es : u*z = a*s := by
      dsimp only [u,z,s]
      rw [L.fn.sec_eq, L.fn.tan_eq]
      dsimp only [I]
      ring
    have key := L.integral_reciprocal_product hu ha eu k
    have du := L.pow.int_defined u j (L.pow.ne_zero _ _ hu)
    have dz := L.pow.int_defined z j hz
    have ez : u ^ j * z ^ j = a ^ j * s ^ j := by rw [← mul_zpow, ← mul_zpow, es]
    have fac : P.pow a ↑k * P.pow s ↑j * (P.pow u ↑j * P.pow z ↑j)⁻¹ = a ^ (k-j) := by
      rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, ez,
        zpow_sub₀ ha]
      have hsj := zpow_ne_zero j (L.pow.ne_zero _ _ hs)
      field_simp
    have val : a ^ (k-j) * (P.pow z ↑j * (P.pow v ↑k)⁻¹) = P.pow u ↑(k-j) * P.pow s ↑j := by
      rw [L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int,
        zpow_sub₀ ha, zpow_sub₀ (L.pow.ne_zero _ _ hu)]
      have ak : a ^ k = u ^ k * v ^ k := by rw [← mul_zpow, eu]
      rw [ak]
      rw [show u ^ k * v ^ k / a ^ j * (z ^ j * (v ^ k)⁻¹) = u ^ k * z ^ j / a ^ j by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        calc
          _ = (u ^ k * z ^ j * (a ^ j)⁻¹) * (v ^ k * (v ^ k)⁻¹) := by ring
          _ = _ := by rw [mul_inv_cancel₀ (zpow_ne_zero k hcos), mul_one]]
      have huj := zpow_ne_zero j (L.pow.ne_zero _ _ hu)
      have haj := zpow_ne_zero j ha
      field_simp
      linear_combination (u ^ k) * ez
    dsimp only [u, s, v, z, a, b, q, P, I] at key du dz fac val
    exact And.intro hF (And.intro key.2.1 (And.intro (L.pow_ne key.2.1)
      (And.intro du (And.intro dz (And.intro key.2.2.1
        (And.intro (mul_ne_zero (L.pow_ne du) (L.pow_ne dz)) (And.intro fac val)))))))
  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder]
  slope_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting]
  obtain ⟨hF, dv, hv, du, dz, da, hp, fac, val⟩ := near.self_of_nhds
  simp only [hj]
  rw [show env "m" + (j : ℂ) = k by rw [← hj, hk]]
  rw [hj] at hF
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · exact (hasDerivAt_const t (env "a" ^ (k-j))).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, h, _⟩ => h)
  · rw [fac, em]
    exact val

noncomputable def integralSecTanSample (s : String) : ℂ :=
  if s = "e" then (Real.pi : ℂ) / 4 else if s = "b" then -1 else 1

open Filter Topology in
theorem rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder_instance :
    IntegralCutPointInstance rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting.offCutComplex.head! integralSecTanSample 0 := by
  refine ⟨?_, ?_, ?_⟩
  all_goals integral_cut_point_values [rubi04_01_00_02Rule028SecPowerTimesTanPowerRewritingIntegralTanOrder, rubi04_01_00_02Rule028SecPowerTimesTanPowerRewriting]
  all_goals norm_num [integralSecTanSample, intValue?_eq_some_iff, -Filter.eventually_and]
  all_goals try exact ⟨⟨1, by norm_num⟩, ⟨2, by norm_num⟩⟩
  · simp only [← Filter.eventually_and]
    filter_upwards [reciprocal_trig_sample_near] with x ⟨_, hc, ht, _, hs, _, _, _, _, _, _⟩
    exact ⟨⟨hc, Or.inr ⟨hs, ⟨1, Int.cast_one.symm⟩⟩⟩, hc, Or.inr ⟨ht, ⟨1, Int.cast_one.symm⟩⟩⟩
  · rw [reciprocal_sample_sin]
    norm_num
    positivity

end OSR.Rubi
