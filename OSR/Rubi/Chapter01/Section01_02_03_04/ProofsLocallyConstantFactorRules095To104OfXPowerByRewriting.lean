module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.LocallyConstantExcluded
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.2.3.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))
        (.pow (.var "e") (.int (-1))))), (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions F' rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "mn"
      = mn, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3, q4, q5⟩ := hc
  subst hj1
  obtain rfl : (2 * n) = n2 := q1.symm
  obtain rfl : ((-1) * n) = mn := q2.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  obtain ⟨d2, w2⟩ := (a1.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  have d3 := a1.1
  obtain ⟨d4, w4⟩ := (a1.zpow L (2)).congr (b := (2 * n)) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a2.add L ((a1.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d6, w6⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + (((-1) * n) * q)))
      (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d8, w8⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q)
      (P.pow ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) (q)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d9, w9⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d10 := v00.1
  have e0 : (d + (e * P.pow (x) (((-1) * n)))) = (e) * P.pow x (((-1) * n)) *
      ((1 + ((d * P.pow (x) (n)) * (e)⁻¹))) := by
    try simp only [w2, w4, w5, w6, w7, w8]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((d + (e * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((d + (e * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d11 := u00.1
  obtain ⟨d12, w12⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_e : e ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((e * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((d + (e * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ +
      (((d * (n * P.pow x (n + -1))) * (e)⁻¹)) * ((1 + ((d * P.pow (x) (n)) * (e)⁻¹)))⁻¹ :=
      logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w2, w4, w5, w6, w7, w8]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have c121 := L.pow.int_defined (e) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (d + (e * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w12 ⊢
    generalize (1 + ((d * P.pow (x) (n)) * (e)⁻¹)) = v0b at *
    try simp only [w2, w4, w5, w6, w7, w8, w9, w12, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w2, w4, w5, w6, w7, w8, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc'
  simp only [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hv
      grind)).const_mul (c := (env "d") * ((env "e"))⁻¹) (by grind)).const_add (1)).congr fun v =>
        by
      slope_values [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads]) rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule104XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]))

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.app2 .add (.pow (.var "d") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
        (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))), (.int 0))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions F' rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.result rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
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

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SimpleZeros I P rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.excluded := by
  intro env hc t hF e he
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc
  simp only [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting, List.mem_singleton] at he
  obtain rfl := he
  have h1 : ∀ᶠ v in nhds t, P.powDefined v (env "n") := hF.mono fun v hv => by
    slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hv
    grind
  obtain ⟨f', h2, h3⟩ := exists_hasDerivAt_add_mul_pow_ne_zero_at_zero L (a := env "d" ^ 2) (b := -1 * env "e" ^ 2)
    (n := 2 * env "n") (by grind) (by grind) (by grind) (L.powDefined_two_mul h1.self_of_nhds)
  refine ⟨_, f', h1.mono fun v hv => ⟨?_, ?_⟩, h2, h3⟩
  · have h4 := L.powDefined_two_mul hv
    slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]
    grind
  · slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads], fun E _ => ⟨(rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros
      (InterpretationLaws.realWithHeads E)).excluded_point_isolated (InterpretationLaws.realWithHeads E),
    rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app2 .add (.pow (.var "d") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))
      (.pow (.var "x") (.app2 .mul (.int 2) (.var "n")))))] _ fun env hc x hF hp => ?_)⟩⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc hx ⊢
  have x0 : (∃ j : ℤ, env "m" = j) ∨ 0 < env "f" ∨ ¬∃ j : ℤ, env "n" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hc
    exact q2.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at h
      exact h) id
  have hp := hp _ (List.mem_singleton.2 rfl)
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hp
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

theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.conditions rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.body rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_cuts_and_zeros ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting.heads]) rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex 
    (fun E => rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_excluded_points_are_simple_zeros (InterpretationLaws.complexWithHeads E))
    fun E => rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule095XPowerTimesTwoBinomialPowersRewriting]))

end OSR.Rubi
