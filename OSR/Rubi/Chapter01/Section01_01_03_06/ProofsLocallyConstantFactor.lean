module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantQuotients
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.3.6: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.conditions rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "e1") (.var "e2"))
        (.app2 .mul (.app2 .mul (.var "f1") (.var "f2")) (.pow (.var "x") (.var "n")))),
        (.var "r"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.conditions F' rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.result rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e1" = e1, env "e2" = e2, env
      "f1" = f1, env "f2" = f2, env "g" = g, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p,
      env "q" = q, env "r" = r at *
  generalize I.ext.fn "k" [r] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = n2 := q1.symm
  have hx : P.powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : P.powDefined (e1 + (f1 * P.pow (x) ((n * (2)⁻¹)))) r := by grind
  have h2 : P.powDefined (e2 + (f2 * P.pow (x) ((n * (2)⁻¹)))) r := by grind
  have e0 : ((e1 * e2) + ((f1 * f2) * P.pow (x) (n))) =
      (e1 + (f1 * P.pow (x) ((n * (2)⁻¹)))) * (e2 + (f2 * P.pow (x) ((n * (2)⁻¹)))) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (r + -1 * K) (u' := (f1 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
      (v' := (f2 * ((n * (2)⁻¹) * P.pow x ((n * (2)⁻¹) + -1))))
    (z' := ((f1 * f2) * (n * P.pow x (n + -1)))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.heads rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.heads], fun E _ => rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e1" = e1, env "e2" = e2, env
      "f1" = f1, env "f2" = f2, env "g" = g, env "m" = m, env "n" = n, env "n2" = n2, env "p" = p,
      env "q" = q, env "r" = r at *
  obtain ⟨⟨_, j, hj⟩, q1, q2, q3, q4⟩ := hc
  obtain rfl : (n * (2)⁻¹) = n2 := q1.symm
  have hx : (PowerExtension.realWithHeads E).powDefined x (n * (2)⁻¹) := by grind
  have hx2 := L.pow_two_mul hx
  have hx3 := L.powDefined_two_mul hx
  rw [show 2 * (n * (2)⁻¹) = n by ring] at hx2 hx3
  have x0 := L.pow.ne_zero _ _ hx
  have x1 := L.pow_sub_one (p := (n * (2)⁻¹)) x0
  have x2 := L.pow_sub_one (p := n) x0
  have h1 : (PowerExtension.realWithHeads E).powDefined (e1 + (f1 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) r := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (e2 + (f2 * (PowerExtension.realWithHeads E).pow (x)
      ((n * (2)⁻¹)))) r := by grind
  have e0 : ((e1 * e2) + ((f1 * f2) * (PowerExtension.realWithHeads E).pow (x) (n))) =
      (e1 + (f1 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) *
        (e2 + (f2 * (PowerExtension.realWithHeads E).pow (x) ((n * (2)⁻¹)))) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.conditions rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.body rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting] at hc'
  simp only [rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (hF.mono fun v hv => by
      slope_values [rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting] at hv ⊢
      have h1 : (PowerExtension.complexWithHeads E).powDefined v (env "n" * 2⁻¹) := by grind
      have h2 := (InterpretationLaws.complexWithHeads E).powDefined_two_mul h1
      rwa [show 2 * (env "n" * 2⁻¹) = env "n" by ring] at h2)

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.heads rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting.heads]) rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_06Rule040XPowerTimesFourBinomialPowersRewriting]))

theorem rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.conditions rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "n")),
        ((.var "x"), (.app2 .mul (.var "n") (.var "q"))),
        ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))), (.var "q"))])
        :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.conditions F' rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.result rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "mn" = mn, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  generalize I.ext.fn "k" [q] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2, q3⟩ := hc
  subst hj1
  obtain rfl : ((-1) * n) = mn := q1.symm
  have a0 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (n) (P.pow x (n)) := ⟨by grind, rfl⟩
  have a2 : PowerEquals P x ((n * q)) (P.pow x ((n * q))) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  have na2 := a2.ne_zero L
  have d1 := a0.1
  have d2 := a1.1
  obtain ⟨d3, w3⟩ := (a1.zpow L (-1)).congr (b := ((-1) * n)) (by push_cast; ring)
  obtain ⟨d4, w4⟩ := (a2.add L ((a1.zpow L j1).zpow L (-1))).congr
      (b := (n * (q + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d5, w5⟩ := (a0.add L (a2.zpow L (-1))).congr (b := (m + (((-1) * n) * q)))
      (by push_cast; ring)
  obtain ⟨d6, w6⟩ := ((PowerEquals.int L x0 (-1)).add L (a1.zpow L (-1))).congr
      (b := (((-1) * n) + (-1))) (by push_cast; ring)
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L x0 (-1)).add L a1).congr (b := (n + (-1)))
      (by push_cast; ring)
  have dv00 : P.powDefined ((d + (c * P.pow (x) (n)))) (q) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((d + (c * P.pow (x) (n)))) (q) (P.pow ((d + (c * P.pow (x) (n)))) (q)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d8, w8⟩ := (v00.add L ((PowerEquals.int L v00n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have d9 := v00.1
  have e0 : (c + (d * P.pow (x) (((-1) * n)))) = P.pow x (((-1) * n)) * ((d + (c * P.pow (x) (n))))
      := by
    try simp only [w3, w4, w5, w6, w7]
    all_goals try generalize P.pow x (m) = y0 at *
    all_goals try generalize P.pow x (n) = y1 at *
    all_goals try generalize P.pow x ((n * q)) = y2 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((c + (d * P.pow (x) (((-1) * n))))) (q)
      (P.pow ((c + (d * P.pow (x) (((-1) * n))))) (q)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d10 := u00.1
  obtain ⟨d11, w11⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (q + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have l0 : ((d * (((-1) * n) * P.pow x (((-1) * n) + -1)))) *
      ((c + (d * P.pow (x) (((-1) * n)))))⁻¹ = (((-1) * n)) * x⁻¹ + ((c * (n * P.pow x (n + -1)))) *
      ((d + (c * P.pow (x) (n))))⁻¹ := logarithmic_derivative_xPower_mul u0n v00n x0 (by
    try simp only [w3, w4, w5, w6, w7]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((((-1) * ((j1 : ℤ) : 𝕜)) + q)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (c + (d * P.pow (x) (((-1) * n)))) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w11 ⊢
    generalize (d + (c * P.pow (x) (n))) = v0b at *
    try simp only [w3, w4, w5, w6, w7, w8, w11, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w3, w4, w5, w6, w7, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat,
      pow_zpow_comm, inv_pow]
    try generalize P.pow x (m) = y0 at *
    try generalize P.pow x (n) = y1 at *
    try generalize P.pow x ((n * q)) = y2 at *
    try generalize P.pow v0b (q) = yv0 at *
    try generalize P.pow u0b (q) = yv1 at *
    first | (field_simp; done) | (field_simp; ring1)

theorem rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.conditions rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.body rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting] at hc'
  simp only [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_power (E := E) (n := (env "n")) (by simp_all) (hF.mono fun v hv => by
      slope_values [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting] at hv
      grind)).const_mul (c := (env "c")) (by grind)).const_add ((env "d"))).congr fun v => by
      slope_values [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.heads]) rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting]))

theorem rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting.heads rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) rubi01_01_03_06Rule035XPowerTimesThreeBinomialPowersRewriting_holds_off_all_cuts

theorem rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.body F'
      [((.var "x"), (.app2 .mul (.var "n") (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.conditions F' rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.result rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" =
      m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  have hm : P.powDefined (g * x) m := by grind
  have hi : P.powDefined x n := by grind
  have hb : P.powDefined (b * P.pow x n) p := by grind
  have x0 := L.pow.ne_zero _ _ hz
  have hx : P.powDefined x m := by
    rcases q2 with ⟨l, rfl⟩ | h
    · exact L.pow.int_defined _ _ x0
    · have := J.mul_pos _ _ _ (J.pos_inv _ h) hm
      rwa [inv_mul_cancel_left₀ q3] at this
  obtain ⟨m0, g0⟩ := L.take_constant q2 rfl hm hx
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hb hb (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.mul_int x n (-j) hi
  obtain ⟨m4, g4⟩ := L.alg.add _ _ _ hz m2
  rw [show n * p + n * ((-j : ℤ) : 𝕜) = n * (p + -1 * j) by push_cast; ring] at m4 g4
  obtain ⟨m5, g5⟩ := L.alg.add _ _ _ hx hz
  have m6 := L.pow.int_defined b j q4
  refine ⟨by grind, by grind, by ring, ?_⟩
  have n1 := L.pow_ne hz
  have n2 := zpow_ne_zero j q4
  have n3 := zpow_ne_zero j (L.pow_ne hi)
  rw [g0, g1, g4, g5, g2, L.pow.pow_int]
  simp only [zpow_neg, zpow_zero, zpow_one, mul_one, mul_zpow]
  generalize P.pow x (n * p) = y1 at *
  generalize b ^ j = y2 at *
  generalize P.pow x n ^ j = y3 at *
  field_simp

theorem rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.conditions rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.body rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting] at hc'
  simp only [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.heads rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting.heads]) rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_03_06Rule002TwoXPowersTimesTwoBinomialPowersRewriting]))

end OSR.Rubi
