module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Extracting the variable from a quadratic without a constant term -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- An integral shift preserves the power branch. -/
def rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder : CalculusRule := { rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:19"
  conditions := [.int (.var "p")] }

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder.conditions
      rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder.body rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder.result
      rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hD, hQ⟩ := hF
  obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hcs
  have he := left_ne_zero_of_mul (K.ne_zero _ _ hD.self_of_nhds)
  have hep : P.powDefined e n := K.int_defined _ n he
  have hep0 : P.pow e n ≠ 0 := by
    rw [K.pow_int]
    exact zpow_ne_zero n he
  have hfac : ∀ x : 𝕜, b * x + c * x ^ 2 = x * (b + c * x) := fun x => by ring
  have hDp := hD.mono fun x hx => K.defined_add_int n hx
  have hY : ∀ᶠ x in 𝓝 t, P.powDefined (b + c * x) n := hQ.mono fun x hx =>
    K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
  refine ⟨⟨hDp, hY⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert hΦ.const_mul (P.pow e n)⁻¹ using 1
  rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), hfac t]
  simp only [K.pow_int] at hep0 ⊢
  rw [mul_zpow, mul_zpow]
  field_simp

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder_holds_real : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder_holds_complex : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingAtIntegralQuadraticOrder_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The source forces the two varying factors to be positive whenever the quadratic order is nonintegral. -/
def rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingOnPositiveRealFactors : CalculusRule := { rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingOnPositiveRealFactors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:19"
  conditions := [.gt (.var "e") (.int 0),
    .or (.nint (.var "m")) (.ge (.var "b") (.int 0)),
    .or (.nint (.var "m")) (.ge (.int 0) (.var "c"))] }

theorem rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingOnPositiveRealFactors_holds_real : rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingOnPositiveRealFactors.HoldsForAllExponents .real := by
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingOnPositiveRealFactors, rubi01_02_01_03Version4_16Rule019XPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hbguard, hcguard⟩ := hcs
  change 0 < e at he
  obtain ⟨hD, hQ⟩ := hF
  have hfac : ∀ x : ℝ, b * x + c * x ^ 2 = x * (b + c * x) := fun x => by ring
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨n, rfl⟩ := hp
    have hep := K.int_defined e n he.ne'
    have hep0 : PowerExtension.real.pow e n ≠ 0 := by
      rw [K.pow_int]
      exact zpow_ne_zero n he.ne'
    have hDp := hD.mono fun x hx => K.defined_add_int n hx
    have hY : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b + c * x) n := hQ.mono fun x hx =>
      K.int_defined _ n (right_ne_zero_of_mul (hfac x ▸ K.ne_zero _ _ hx))
    refine ⟨⟨hDp, hY⟩, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
    convert hΦ.const_mul (PowerExtension.real.pow e n)⁻¹ using 1
    rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hD.self_of_nhds), hfac t]
    simp only [K.pow_int] at hep0 ⊢
    rw [mul_zpow, mul_zpow]
    field_simp
  have hpos : ∀ᶠ x in 𝓝 t, 0 < x ∧ 0 < b + c * x := (hD.and hQ).mono fun x ⟨hxD, hxQ⟩ => by
    have hQ0 : 0 < x * (b + c * x) := hfac x ▸ ((real_pow_defined_iff _ _).1 hxQ).resolve_right (fun h => hp h.2)
    have hx : 0 < x := by
      by_cases hm : ∃ k : ℤ, m = k
      · obtain ⟨k, hk⟩ := hm
        have hint := (FieldInterpretation.real.toInt?_eq _ _).2 hk
        have hb := hbguard.resolve_left fun h => h k hint
        have hc := hcguard.resolve_left fun h => h k hint
        have hb0 : 0 ≤ b := hb.elim le_of_lt fun h => h.symm.le
        have hc0 : c ≤ 0 := hc.elim le_of_lt fun h => h.symm.le
        by_contra! hx
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hx (add_nonneg hb0 (mul_nonneg_of_nonpos_of_nonpos hc0 hx)))) hQ0
      · have hD0 : 0 < e * x := ((real_pow_defined_iff _ _).1 hxD).resolve_right (fun h => hm h.2)
        exact pos_of_mul_pos_right hD0 he.le
    exact ⟨hx, pos_of_mul_pos_right hQ0 hx.le⟩
  have hscale : PowerExtension.real.powDefined e p := .inl he
  have hscale0 : PowerExtension.real.pow e p ≠ 0 := (Real.rpow_pos_of_pos he _).ne'
  refine ⟨⟨hpos.mono (fun x hx => Or.inl (mul_pos he hx.1)), hpos.mono (fun x hx => Or.inl hx.2)⟩,
    fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert hΦ.const_mul (PowerExtension.real.pow e p)⁻¹ using 1
  obtain ⟨ht, hy⟩ := hpos.self_of_nhds
  simp only [hfac, real_pow_eq, Real.rpow_add (mul_pos he ht),
    Real.mul_rpow he.le ht.le, Real.mul_rpow ht.le hy.le]
  have hn : e ^ p ≠ 0 := hscale0
  field_simp

end OSR.Rubi
