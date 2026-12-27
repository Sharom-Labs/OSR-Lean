module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSquares

@[expose] public section

/-!
# Rubi section 1.1.2.4: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.body F'
      [((.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul
        (.app2 .mul (.var "b") (.var "d")) (.pow (.var "x") (.int 4)))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.conditions F' rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.result rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : P.powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : P.powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  obtain ⟨u0, v0, z0, d1, d2, d3, d4, h5⟩ := L.mul_pow_defined_and_eq_mul_pow (K := K) hj h1 h2 hz e0
  have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * K) (u' := (b * (2 * x ^ 1 * 1))) (v' := (d * (2 * x ^ 1 * 1)))
    (z' := ((b * d) * (4 * x ^ 3 * 1))) u0 v0 e0 (by grind)
  refine ⟨by grind, by grind, by linear_combination l, by grind⟩

theorem rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.heads], fun E _ => rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting] at hc hx ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" =
      p at *
  obtain ⟨⟨_, j, hj⟩, q1, q2⟩ := hc
  have h1 : (PowerExtension.realWithHeads E).powDefined (a + (b * (x) ^ 2)) p := by grind
  have h2 : (PowerExtension.realWithHeads E).powDefined (c + (d * (x) ^ 2)) p := by grind
  have e0 : ((a * c) + ((b * d) * (x) ^ 4)) =
      (a + (b * (x) ^ 2)) * (c + (d * (x) ^ 2)) := by grind
  exact powDefined_of_eq_product_real h1 h2 e0

theorem rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.conditions rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.body rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting] at hc'
  simp only [rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact hasNonzeroDerivativeNear_of_varying_base _ hc (by decide) (.of_forall fun v => by slope_values [rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting])

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.heads rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting.heads]) rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_04Rule010XPowerTimesTwoQuadraticBinomialPowersRewriting]))

theorem rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.app2 .mul (.int 2) (.var "p")))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p, env "q" =
      q at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨⟨_, j1, hj1⟩, q1, q2⟩ := hc
  subst hj1
  have sc0 : (e * x) = e * (x) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right) sc0 (by grind) (by grind)
  rw [sg0]
  have a0 : PowerEquals P x ((2 * p)) (P.pow x ((2 * p))) := ⟨by grind, rfl⟩
  have a1 : PowerEquals P x (m) (P.pow x (m)) := ⟨by grind, rfl⟩
  have x0 := L.pow.ne_zero _ _ a0.1
  have na0 := a0.ne_zero L
  have na1 := a1.ne_zero L
  obtain ⟨d1, w1⟩ := (((PowerEquals.int L x0 j1).zpow L (-2)).add L a0).congr
      (b := (2 * (p + ((-1) * ((j1 : ℤ) : 𝕜))))) (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (a1.add L a0).congr (b := (m + (2 * p))) (by push_cast; ring)
  have d3 := a1.1
  have e0 : (b * (x) ^ 2) = (b) * x ^ 2 := by
    try simp only [w1, w2]
    all_goals try generalize P.pow x ((2 * p)) = y0 at *
    all_goals try generalize P.pow x (m) = y1 at *
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P ((b * (x) ^ 2)) (p) (P.pow ((b * (x) ^ 2)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d4 := u00.1
  obtain ⟨d5, w5⟩ := (u00.add L ((PowerEquals.int L u0n j1).zpow L (-1))).congr
      (b := (p + ((-1) * ((j1 : ℤ) : 𝕜)))) (by push_cast; ring)
  have k_b : b ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have c51 := L.pow.int_defined (b) j1 (by simp_all)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · ring1
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (b * (x) ^ 2) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    have z01 := congrArg (· ^ j1) f0
    simp only [mul_zpow] at z01
    simp only [← hu0] at nu00 u0n w5 ⊢
    try simp only [w1, w2, w5, L.pow.pow_int, zpow_neg_one]
    simp only [z01, w1, w2, one_zpow, zpow_neg_one, inv_zpow, zpow_neg, zpow_ofNat, pow_zpow_comm,
      inv_pow]
    try generalize P.pow x ((2 * p)) = y0 at *
    try generalize P.pow x (m) = y1 at *
    try generalize P.pow u0b (p) = yv0 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      ((HasNonzeroDerivativeNear.var t).const_add (0)).congr fun v => by
      slope_values [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.heads rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting.heads]) rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_01_02_04Rule012TwoXPowersTimesQuadraticBinomialPowerRewriting]))

end OSR.Rubi
