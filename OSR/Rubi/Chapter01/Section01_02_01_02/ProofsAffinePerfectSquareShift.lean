module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
public import OSR.Toolkit.HalfIntegerExponentLaws
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsVersion4_16Rules015To017OfLinearPowerAndQuadraticPowerByRewriting

@[expose] public section
noncomputable section

/-! # Combining orders on an affine base of a perfect square -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- A nonintegral source order supplies a branch; alternatively, an integer shift preserves it. -/
def rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift : CalculusRule := { rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:17"
  conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .or (.nint (.var "m")) (.int (.app2 .mul (.int 2) (.var "p"))),
    .or (.ne (.var "c") (.int 0)) (.eq (.var "e") (.int 0))] }

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (E : Toolkit.PowAddLawForNonintegerExponent I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift.conditions rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift.body
      rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift.result
      rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift, rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, hm, hc⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hshift : ∀ u : 𝕜, P.powDefined u m →
      P.powDefined u (m + 2 * p) ∧ P.powDefined u (2 * p) ∧ P.pow u (2 * p) ≠ 0 ∧
      P.pow u (m + 2 * p) = P.pow u m * P.pow u (2 * p) := by
    intro u hu
    rcases hm with hm | hm
    · exact ⟨(E _ _ _ hm hu).1, E _ _ _ hm hu⟩
    · obtain ⟨j, hj⟩ := exists_eq_intCast_of_toInt? hm
      rw [hj]
      have hn := K.ne_zero _ _ hu
      exact ⟨K.defined_add_int j hu, K.int_defined _ j hn,
        by rw [K.pow_int]; exact zpow_ne_zero j hn,
        by rw [K.pow_add_int u m j hn, K.pow_int]⟩
  have hE := hD.mono fun v hv => (hshift _ hv).2
  have hmp := hD.mono fun v hv => (hshift _ hv).1
  refine ⟨hmp, fun Φ hΦ => ⟨⟨hQ, hE.mono fun v hv => hv.1, hE.mono fun v hv => Or.inl hv.2.1⟩, ?_⟩⟩
  obtain ⟨hE1, hE2, hE3⟩ := hE.self_of_nhds
  have hDn := K.ne_zero _ _ hD.self_of_nhds
  have hQn := K.ne_zero _ _ hQ.self_of_nhds
  have hrel : (b + 2 * c * t) * (d + e * t) = 2 * e * (a + b * t + c * t ^ 2) := by
    rcases hc with hc | he
    · apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hc)
      linear_combination (b + 2 * c * t) * h1 + e * h0
    · subst e
      have hbc : b = 0 ∨ c = 0 := by
        by_cases hc : c = 0
        · exact .inr hc
        · exact .inl (by grind)
      have hb : b = 0 := by rcases hbc with hb | hc <;> grind
      have hc : c * d = 0 := by grind
      simp [hb, mul_assoc, show c * t * d = 0 by calc
        c * t * d = c * d * t := by ring
        _ = 0 := by simp [hc]]
  have h := ((K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hQ.self_of_nhds
    (hasDerivAt_trinomial a b c t)).mul ((K.hasDerivAt_affine_pow_div hE1).inv hE2)).mul hΦ
  convert h using 1
  simp only [Pi.mul_apply, Pi.inv_apply]
  rw [hE3]
  generalize P.pow (d + e * t) (2 * p) = V at hE2 ⊢
  generalize P.pow (d + e * t) m = U
  generalize P.pow (a + b * t + c * t ^ 2) p = W
  have hz : p * W * (b + 2 * c * t) / (a + b * t + c * t ^ 2) * V⁻¹ +
      W * (-(2 * p * e * V / (d + e * t)) / V ^ 2) = 0 := by
    have hVi := mul_inv_cancel₀ hE2
    have hDi := mul_inv_cancel₀ hDn
    have hQi := mul_inv_cancel₀ hQn
    simp only [div_eq_mul_inv, sq, mul_inv]
    generalize V⁻¹ = Vi at hVi ⊢
    generalize (d + e * t)⁻¹ = Di at hDi ⊢
    generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
    clear * - hVi hDi hQi hrel
    grind
  rw [hz]
  field_simp
  ring

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift_holds_real : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_02_01_02.powAddLawForNonintegerExponent_real

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_02_01_02.powAddLawForNonintegerExponent_complex

theorem rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift_holds_complex : rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule017LinearPowerTimesQuadraticPowerRewritingAtDefinedAffineShift_holds_off_all_cuts

end OSR.Rubi
