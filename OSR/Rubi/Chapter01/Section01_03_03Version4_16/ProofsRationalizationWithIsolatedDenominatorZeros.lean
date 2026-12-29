module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-! # Rationalization with isolated denominator zeros -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Vanishing binomial coefficients are allowed. If `n = 0`, the written denominator
must be a nonzero constant. -/
def rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros : CalculusRule :=
  { rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros"
    legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.3 Miscellaneous algebraic functions:47"
    conditions := [.or (.int (.var "m")) (.or (.defined (.app1 .ln (.var "e"))) (.nint (.var "n"))),
      .or (.ne (.var "n") (.int 0)) (.ne (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2)))] }

noncomputable def rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.heads : List HeadSemantics := rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.heads

theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.conditions rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "c") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.conditions F' rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.result rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros] at hc hF hz ⊢
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "nn" = nn, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2⟩ := hc
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (c + d * P.pow x n) q := by grind
  have hg : P.powDefined (e * x) m := by grind
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  have ew : c * (c ^ 2 + -1 * d ^ 2 * P.pow x (2 * n))⁻¹ + -1 * d * P.pow x n *
      (c ^ 2 + -1 * d ^ 2 * P.pow x (2 * n))⁻¹ = (c + d * P.pow x n)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have k := mul_inv_cancel₀ E0
    rw [hX] at k ⊢
    linear_combination k
  obtain ⟨h1, h2⟩ := J.inv _ _ hU
  have n1 := L.pow_ne hz
  have x0 := L.pow.ne_zero _ _ hz
  have g0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hg)
  rw [ew, show -1 * q = -q by ring, h2]
  refine ⟨by grind, by grind, by field_simp; ring, ?_⟩
  field_simp

theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros_excluded_points_are_simple_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    :
    SimpleZeros I P rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.conditions rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.body rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.excluded := by
  intro env hc t hF e he
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros] at hc
  simp only [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting, List.mem_singleton] at he
  obtain rfl := he
  have h1 : ∀ᶠ v in nhds t, P.powDefined v (env "n") := hF.mono fun v hv => by
    slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros] at hv
    slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hv
    grind
  let c := env "c"
  let d := env "d"
  let n := env "n"
  have hp := L.powDefined_two_mul h1.self_of_nhds
  have hd := ((L.pow.deriv t (2 * n) hp).const_mul (-1 * d ^ 2)).const_add (c ^ 2)
  refine ⟨fun v => c ^ 2 + -1 * d ^ 2 * P.pow v (2 * n), _, h1.mono fun v hv => ⟨?_, ?_⟩,
    hd, ?_⟩
  · have h4 := L.powDefined_two_mul hv
    slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros]
    exact h4
  · slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros]
    rfl
  · intro hz
    change c ^ 2 + -1 * d ^ 2 * P.pow t (2 * n) = 0 at hz
    have hc0 : c + d * P.pow t n ≠ 0 := by
      have hv := hF.self_of_nhds
      slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros] at hv
      slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hv
      grind [L.pow.ne_zero]
    have hd0 : d ≠ 0 := by
      intro h
      have hcz : c = 0 := by simpa [h] using hz
      exact hc0 (by simp [h, hcz])
    have hn0 : n ≠ 0 := by
      intro h
      have hpow : P.pow t (2 * n) = 1 := by
        rw [h, mul_zero]
        simpa using L.pow.pow_int t 0
      rw [hpow] at hz
      rcases hc.2 with hn | hcd
      · exact hn h
      · apply hcd
        linear_combination hz
    have hm1 := L.shift (v := t) (e := 2 * n + -1) (r := P.pow t (2 * n) * t⁻¹) 1 (-1) hp rfl
      (by push_cast; ring) (by simp [n])
    have hd1 : P.powDefined t (2 * n - 1) := by simpa [sub_eq_add_neg] using hm1.1
    exact mul_ne_zero (by simp [hd0]) (mul_ne_zero (mul_ne_zero (by norm_num) hn0) (L.pow_ne hd1))

theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.heads rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros.heads, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
      ⟨(rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros_excluded_points_are_simple_zeros (InterpretationLaws.realWithHeads E)).excluded_point_isolated (InterpretationLaws.realWithHeads E),
    rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.pow (.var "c") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))
      (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros] at hc hx ⊢
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "e" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2⟩ := hc
    exact q1.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros] at h
      exact h) id
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewritingWithIsolatedDenominatorZeros] at hp
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "nn" = nn, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2⟩ := hc
  have hg : (PowerExtension.realWithHeads E).powDefined (e * x) m := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  rcases x0 with h | h | h
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inl h) rfl
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inr h) rfl
  · have dx : (PowerExtension.realWithHeads E).powDefined x n := by grind
    exact .inl (dx.resolve_right fun k => h k.2)

end OSR.Rubi
