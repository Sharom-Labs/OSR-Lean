module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Both transferred affine powers are integral. The balancing cosecant power cancels, leaving `g^p`. -/
def rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegralOrders : CalculusRule :=
  { rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegralOrders"
    result := .app2 .mul (.pow (.var "g") (.var "p")) (.var "I1")
    conditions := [.int (.var "m"), .int (.var "n"),
      .eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 0)] }

def rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegralOrders.heads : List HeadSemantics := []

theorem rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegralOrders_holds_complex :
    rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegralOrders.HoldsForAllExponentsWithHeads
      rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegralOrders.heads .complex :=
  .of_off_all_cuts (by decide) ⟨by trivial, fun E _ => by
    let L := InterpretationLaws.complexWithHeads E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
    slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAtIntegralOrders] at hc hF ⊢
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc

    slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
    obtain ⟨⟨j, hj⟩, ⟨k, hk⟩, hp⟩ := hc
    have hm := (I.toInt?_eq _ _).1 hj
    have hn := (I.toInt?_eq _ _).1 hk
    subst m n
    have hp' : p = ((-j - k : ℤ) : ℂ) := by push_cast; linear_combination hp
    subst p
    let W (v : ℂ) := I.sin (e + f * v)
    have h₀ (v : ℂ) (hW : W v ≠ 0) (A B : ℂ) : A + B * (W v)⁻¹ = (B + A * W v) * (W v)⁻¹ := by
      field_simp
      ring
    have hFn (v : ℂ) (h : I.fnDefined .csc (e + f * v)) : I.fn .csc (e + f * v) = (W v)⁻¹ := by
      rw [L.fn.csc_eq]
    have hW := L.fn.csc_ne _ hF.self_of_nhds.1.1.1
    refine ⟨fun _ => g ^ (-j - k), hasDerivAt_const t _, ?_, ?_⟩
    · rw [hFn t hF.self_of_nhds.1.1.1, h₀ t hW a b, h₀ t hW c d]
      simp only [PowerExtension.complexWithHeads, Complex.cpow_intCast, mul_zpow]
      rw [show (g ^ (-j - k) * (W t)⁻¹ ^ (-j - k)) * ((b + a * W t) ^ j * (W t)⁻¹ ^ j) *
        ((d + c * W t) ^ k * (W t)⁻¹ ^ k) = g ^ (-j - k) * ((b + a * W t) ^ j * (d + c * W t) ^ k) *
        (((W t)⁻¹ ^ (-j - k) * (W t)⁻¹ ^ j) * (W t)⁻¹ ^ k) by ring]
      rw [← zpow_add₀ (inv_ne_zero hW), ← zpow_add₀ (inv_ne_zero hW), show -j - k + j + k = 0 by omega, zpow_zero, mul_one]
    · refine hF.mono fun v h => ?_
      have s0 := L.fn.csc_ne _ h.1.1.1
      have csc := hFn v h.1.1.1
      have hB := L.pow.ne_zero _ _ h.1.2.2
      have hD := L.pow.ne_zero _ _ h.2.2
      have hG := L.pow.ne_zero _ _ h.1.1.2
      rw [csc, h₀ v s0 a b] at hB
      rw [csc, h₀ v s0 c d] at hD
      exact ⟨⟨L.pow.int_defined _ j (left_ne_zero_of_mul hB), L.pow.int_defined _ k (left_ne_zero_of_mul hD)⟩,
        L.pow.int_defined _ (-j - k) (left_ne_zero_of_mul hG), Complex.cpow_intCast _ _⟩⟩

end OSR.Rubi
