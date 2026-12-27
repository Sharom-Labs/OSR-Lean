module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03Version4_16.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.3.3: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "c") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.result rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "nn" = nn, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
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

theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    :
    SimpleZeros I P rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.body rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.excluded := by
  intro env hc t hF e he
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hc
  simp only [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting, List.mem_singleton] at he
  obtain rfl := he
  have h1 : ∀ᶠ v in nhds t, P.powDefined v (env "n") := hF.mono fun v hv => by
    slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hv
    grind
  obtain ⟨f', h2, h3⟩ := exists_hasDerivAt_add_mul_pow_ne_zero_at_zero L (a := env "c" ^ 2) (b := -1 * env "d" ^ 2)
    (n := 2 * env "n") (by grind) (by grind) (by grind) (L.powDefined_two_mul h1.self_of_nhds)
  refine ⟨_, f', h1.mono fun v hv => ⟨?_, ?_⟩, h2, h3⟩
  · have h4 := L.powDefined_two_mul hv
    slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting]
    grind
  · slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting]

theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.heads rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
      ⟨(rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.realWithHeads E)).excluded_point_isolated (InterpretationLaws.realWithHeads E),
    rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.pow (.var "c") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))
      (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "e" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5⟩ := hc
    exact q1.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at h
      exact h) id
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hp
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" =
      n, env "nn" = nn, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5⟩ := hc
  have hg : (PowerExtension.realWithHeads E).powDefined (e * x) m := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  rcases x0 with h | h | h
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inl h) rfl
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inr h) rfl
  · have dx : (PowerExtension.realWithHeads E).powDefined x n := by grind
    exact .inl (dx.resolve_right fun k => h k.2)

theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.body rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.heads rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_cuts_and_zeros ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex 
    (fun E => rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_03_03Version4_16Rule047XPowerTimesTwoBinomialPowersRewriting]))

end OSR.Rubi
