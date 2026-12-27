module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.PowerIdentities
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 1.2.1.2: a locally constant factor taken out of the integral

The factor has the logarithmic derivative 0 (`InterpretationLaws.rewriting_holds_of_logarithmic_derivative`).
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1))))), (.var "m")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e"))
        (.var "x"))) (.pow (.var "d") (.int (-1)))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have sc0 : (d + (e * x)) = d * ((1 + ((e * x) * (d)⁻¹))) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | grind
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc0 (by grind) (by grind)
  have sc1 : (a + (c * (x) ^ 2)) = a * (((1 + ((e * x) * (d)⁻¹))) *
      (((d + (((-1) * e) * x)) * (d)⁻¹))) := by
    field_simp
    first
      | ring1
      | linear_combination (1) * q1
      | linear_combination (-1) * q1
      | linear_combination (1) * q2
      | linear_combination (-1) * q2
      | linear_combination (1) * q3
      | linear_combination (-1) * q3
      | linear_combination (1) * q4
      | linear_combination (-1) * q4
      | linear_combination (1) * q5
      | linear_combination (-1) * q5
      | linear_combination (1) * q6
      | linear_combination (-1) * q6
      | linear_combination (1) * q7
      | linear_combination (-1) * q7
      | linear_combination (1) * q8
      | linear_combination (-1) * q8
      | grind
  obtain ⟨sk1, sg1⟩ := L.take_conjugates J (a := 1) (z := ((e * x) * (d)⁻¹)) (p := p) (.inr J.one)
      (by ring1) (by
      first | ring1 | (field_simp; done) | (field_simp; ring1) | grind) (by
      first
        | exact q1
        | exact q1.imp id And.right
        | exact q2
        | exact q2.imp id And.right
        | exact q3
        | exact q3.imp id And.right
        | exact q4
        | exact q4.imp id And.right
        | exact q5
        | exact q5.imp id And.right
        | exact q6
        | exact q6.imp id And.right
        | exact q7
        | exact q7.imp id And.right
        | exact q8
        | exact q8.imp id And.right) sc1 (by grind) (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 (-1) ((m + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sd1, se1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := a) (p := p) (q := p) 1 0 (1) ((p + 1))
      (by assumption)
    (by assumption) (by push_cast; ring)
  obtain ⟨sp0, se_0⟩ := L.alg.add ((1 + ((e * x) * (d)⁻¹))) (m) (p) (by grind) (by grind)
  rw [sg0, sg1]
  simp only [se0, se1, se_0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by
    first | ring1 | (field_simp; done) | (field_simp; ring1)
  simp only [oh0]
  have dv00 : P.powDefined (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)
      (P.pow (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)) := ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  have d2 := v00.1
  have g_a : a ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_d : d ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have g_e : e ≠ 0 := by first | grind | (rintro rfl; simp_all)
  have e0 : ((d + (((-1) * e) * x)) * (d)⁻¹) = (d * (a)⁻¹) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) :=
      by
    first
      | done
      | linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((a * d * e))⁻¹) * q1
    all_goals first
      | ring1
      | (field_simp; done)
      | (field_simp; ring1)
      | grind
  have u00 : PowerEquals P (((d + (((-1) * e) * x)) * (d)⁻¹)) (p)
      (P.pow (((d + (((-1) * e) * x)) * (d)⁻¹)) (p)) := ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d3 := u00.1
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_a : a ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : (((((-1) * e) * 1) * (d)⁻¹)) * (((d + (((-1) * e) * x)) * (d)⁻¹))⁻¹ =
      (((c * 1) * (e)⁻¹)) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))⁻¹ := logDeriv_eq_of_constant_multiple u0n v00n (by
    first | ring1 | (field_simp; done) | (field_simp; ring1) | (field_simp; grind) | grind)
  have pb0 : (d + (((-1) * e) * x)) ≠ 0 := fun h => (L.pow.ne_zero _ (p) (by grind) :
      ((d + (((-1) * e) * x)) * (d)⁻¹) ≠ 0) (by rw [h, zero_mul])
  have t0 : ((((-1) * e) * 1)) * ((d + (((-1) * e) * x)))⁻¹ = (((((-1) * e) * 1) * (d)⁻¹)) *
      (((d + (((-1) * e) * x)) * (d)⁻¹))⁻¹ := by
    first | (field_simp; done) | (field_simp; ring1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination ((p + 1)) * l0 + ((p + 1)) * t0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = ((d + (((-1) * e) * x)) * (d)⁻¹) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w4 ⊢
    generalize ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) = v0b at *
    try simp only [w1, w4, L.pow.pow_int, zpow_neg_one]
    try generalize P.pow v0b (p) = yv0 at *
    try generalize P.pow u0b (p) = yv1 at *
    first
      | (field_simp; done)
      | (field_simp; ring1)
      | (simp only [f0]; field_simp; done)
      | (simp only [f0]; field_simp; ring1)

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have ha : (∃ j : ℤ, p = j) ∨ 0 < a := q3
  have k1 : a + c * x ^ 2 = a * ((1 + e * x * d⁻¹) * ((d + -1 * e * x) * d⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination x ^ 2 * q1
  obtain ⟨hD, hE⟩ := powDefined_conjugate_factors_real (E := E) (s := 2) two_pos ha (by field_simp; ring) k1
    (by grind)
  have k2 : d + e * x = d * (1 + e * x * d⁻¹) := by
    field_simp
  have hn := powDefined_of_mul_of_int_or_pos_real (E := E) (p := m) (by grind) q2 k2
  have k3 : ((d + -1 * e * x) * d⁻¹) = d * a⁻¹ * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hV : (∃ j : ℤ, p = j) ∨ 0 < d * a⁻¹ := by
    rcases ha with h | h
    · exact .inl h
    · exact hk1.imp id fun h1 => mul_pos h1 (inv_pos.2 h)
  have hv := powDefined_of_mul_of_int_or_pos_real (E := E) hE hV k3
  exact ⟨hn, hD, hE, hv⟩

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := ((-1) * (env "e")) * ((env "d"))⁻¹) (by grind)).const_add
        ((env "d") * ((env "d"))⁻¹)).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c") * ((env "e"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]))

end OSR.Rubi
