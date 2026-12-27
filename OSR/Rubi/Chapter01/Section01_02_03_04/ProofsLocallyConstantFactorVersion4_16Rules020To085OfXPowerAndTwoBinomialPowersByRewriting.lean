module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.2.3.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1))))
        (.pow (.var "x") (.var "n")))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain ⟨hz0, hz1⟩ := hz
  have hx : P.powDefined x n := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := n) x0
  have x2 : P.pow x (2 * n + -1) = P.pow x n * P.pow x (n + -1) := by
    rw [L.pow_sub_one (p := 2 * n) x0, x1, hx2]
    ring
  have o0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * P.pow (x) (n))) =
      ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) := by ring
  simp only [o0] at hz0 hz1 ⊢
  have h1 : P.powDefined (a + (c * P.pow (x) ((2 * n)))) p := by
    first
      | exact hF
      | exact hF.1
      | exact hF.2
      | exact hF.1.1
      | exact hF.1.2
      | exact hF.2.1
      | exact hF.2.2
      | 
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have e0 : (a + (c * P.pow (x) ((2 * n)))) = (1) * (((d + (e * P.pow (x) (n)))) *
      (((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)))) := by grind
  have h2 : P.powDefined (d + (e * P.pow (x) (n))) p := by grind
  have h3 : P.powDefined ((a * (d)⁻¹) + ((c * P.pow (x) (n)) * (e)⁻¹)) p := by grind
  obtain ⟨u0, v0, w0, d1, d2, d3, d4, d5, h5⟩ := L.pow_eq_const_mul_two_base_pow (K := K) hj h1 h2 h3 e0
  rw [show P.pow 1 K = 1 by rw [hj, L.pow.pow_int, one_zpow], one_mul] at h5
  have l := logDeriv_of_eq_const_mul_grouped_product (u' := (c * ((2 * n) * P.pow x ((2 * n) + -1))))
      (v' := (e * (n * P.pow x (n + -1)))) (w' := ((c * (n * P.pow x (n + -1))) * (e)⁻¹)) u0 v0 w0
      e0 (by
    simp only [x2, hx2]
    generalize P.pow x n = y, P.pow x (n + -1) = y' at *
    clear * - q2 q3 q4 q5 q6
    grind)
  obtain ⟨g0, g0'⟩ := L.alg.add ((d + (e * P.pow (x) (n)))) (q) (p) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow ((f * x)) (m)) * (P.pow ((d + (e * P.pow (x) (n)))) (q)) *
      h5

theorem rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "e")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting]⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting] at hv
      grind)).const_mul (c := ((env "c") * ((env "e"))⁻¹)) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting]⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _
      (by simp [rubi01_02_03_04Version4_16Rule020XPowerTimesTwoBinomialPowersRewriting]))

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  obtain rfl := q1
  obtain ⟨hz, hE⟩ := hz
  have hU : P.powDefined (d + e * P.pow x n) q := by grind
  have hg : P.powDefined (f * x) m := by grind
  have E0 := L.pow.ne_zero _ _ hE
  have u0 := L.pow.ne_zero _ _ hU
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at dxx
  have ew : d * (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ + -1 * e * P.pow x n *
      (d ^ 2 + -1 * e ^ 2 * P.pow x (2 * n))⁻¹ = (d + e * P.pow x n)⁻¹ := by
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

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    :
    SimpleZeros I P rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.excluded := by
  intro env hc t hF e he
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc
  simp only [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting, List.mem_singleton] at he
  obtain rfl := he
  have h1 : ∀ᶠ v in nhds t, P.powDefined v (env "n") := hF.mono fun v hv => by
    slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hv
    grind
  obtain ⟨f', h2, h3⟩ := exists_hasDerivAt_add_mul_pow_ne_zero_at_zero L (a := env "d" ^ 2) (b := -1 * env "e" ^ 2)
    (n := 2 * env "n") (by grind) (by grind) (by grind) (L.powDefined_two_mul h1.self_of_nhds)
  refine ⟨_, f', h1.mono fun v hv => ⟨?_, ?_⟩, h2, h3⟩
  · have h4 := L.powDefined_two_mul hv
    slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]
    grind
  · slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ =>
      ⟨(rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.realWithHeads E)).excluded_point_isolated (InterpretationLaws.realWithHeads E),
    rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.pow (.var "d") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
      (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "f" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact q2.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at h
      exact h) id
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hp
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" =
      n, env "n2" = n2, env "p" = p, env "q" = q at *
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
  have hg : (PowerExtension.realWithHeads E).powDefined (f * x) m := by grind
  refine ⟨?_, .inr ⟨hp, 0, by simp⟩⟩
  rcases x0 with h | h | h
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inl h) rfl
  · exact powDefined_of_mul_of_int_or_pos_real hg (.inr h) rfl
  · have dx : (PowerExtension.realWithHeads E).powDefined x n := by grind
    exact .inl (dx.resolve_right fun k => h k.2)

theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_cuts_and_zeros ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex 
    (fun E => rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Version4_16Rule085XPowerTimesTwoBinomialPowersRewriting]))

end OSR.Rubi
