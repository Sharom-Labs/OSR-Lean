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

/-- The coefficient relation and constant powers used by the common logarithmic derivative. -/
abbrev rule051FactorConditions : List Condition :=
  [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
    (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
   .or (.int (.var "m")) (.gt (.var "d") (.int 0)), .ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_restricted_factors {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} {cs : List Condition}
    (hcs : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rule051FactorConditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1))))), (.var "m")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hcs env hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hF hz ⊢
  slope_values [rule051FactorConditions] at hc
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q6, q7⟩ := hc
  have sc0 : (d + (e * x)) = d * ((1 + ((e * x) * (d)⁻¹))) := by
    field_simp
  obtain ⟨sk0, sg0⟩ := L.take_constant (p := m) q2 sc0 (by grind) (by grind)
  obtain ⟨sd0, se0⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 (-1) ((m + (-1)))
      (by assumption)
    (by assumption) (by push_cast; ring)
  rw [sg0]
  simp only [se0, zpow_zero, zpow_one, mul_one]
  have oh0 : ((a * (d)⁻¹) + ((c * (e)⁻¹) * x)) = ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) := by
    ring1
  simp only [oh0]
  have dv00 : P.powDefined ((1 + ((e * x) * (d)⁻¹))) (p) := by grind
  have v00n := L.pow.ne_zero _ _ dv00
  have v00 : PowerEquals P ((1 + ((e * x) * (d)⁻¹))) (p) (P.pow ((1 + ((e * x) * (d)⁻¹))) (p)) :=
      ⟨dv00, rfl⟩
  have nv00 := v00.ne_zero L
  have dv01 : P.powDefined ((1 + ((e * x) * (d)⁻¹))) (m) := by grind
  have v01 : PowerEquals P ((1 + ((e * x) * (d)⁻¹))) (m) (P.pow ((1 + ((e * x) * (d)⁻¹))) (m)) :=
      ⟨dv01, rfl⟩
  have nv01 := v01.ne_zero L
  obtain ⟨d1, w1⟩ := ((PowerEquals.int L v00n (1)).add L v00).congr (b := (p + 1))
      (by push_cast; ring)
  obtain ⟨d2, w2⟩ := (v01.add L v00).congr (b := (m + p)) rfl
  have d3 := v01.1
  have dv10 : P.powDefined (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p) := by grind
  have v10n := L.pow.ne_zero _ _ dv10
  have v10 : PowerEquals P (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)
      (P.pow (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) (p)) := ⟨dv10, rfl⟩
  have nv10 := v10.ne_zero L
  obtain ⟨d4, w4⟩ := ((PowerEquals.int L v10n (1)).add L v10).congr (b := (p + 1))
      (by push_cast; ring)
  have d5 := v10.1
  have g_d : d ≠ 0 := by grind
  have g_e : e ≠ 0 := by grind
  have e0 : (a + (c * (x) ^ 2)) = (d) * ((1 + ((e * x) * (d)⁻¹))) *
      (((a * (d)⁻¹) + ((c * x) * (e)⁻¹))) := by
    linear_combination (norm := (field_simp; ring1)) (((-1) * x) * ((d * e))⁻¹) * q1
  have u00 : PowerEquals P ((a + (c * (x) ^ 2))) (p) (P.pow ((a + (c * (x) ^ 2))) (p)) :=
      ⟨by grind, rfl⟩
  have u0n := L.pow.ne_zero _ _ u00.1
  have nu00 := u00.ne_zero L
  have d6 := u00.1
  obtain ⟨d7, w7⟩ := ((PowerEquals.int L u0n (1)).add L u00).congr (b := (p + 1))
      (by push_cast; ring)
  have k_d : d ≠ 0 := by
    rintro rfl
    exact u0n (by rw [e0]; simp)
  have l0 : ((c * (2 * x ^ 1 * 1))) * ((a + (c * (x) ^ 2)))⁻¹ = (((e * 1) * (d)⁻¹)) *
      ((1 + ((e * x) * (d)⁻¹)))⁻¹ + (((c * 1) * (e)⁻¹)) * (((a * (d)⁻¹) + ((c * x) * (e)⁻¹)))⁻¹ :=
      logDeriv_of_eq_const_mul_product (k := d) u0n v00n v10n (e0.trans (by ring1)) (by
    linear_combination (norm := (field_simp; ring1)) ((-1) * ((d * e))⁻¹) * q1)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination ((p + 1)) * l0
  · obtain ⟨u0b, hu0⟩ : ∃ u, u = (a + (c * (x) ^ 2)) := ⟨_, rfl⟩
    have f0 := hu0.trans e0
    simp only [← hu0] at nu00 u0n w7 ⊢
    generalize (1 + ((e * x) * (d)⁻¹)) = v0b at *
    generalize ((a * (d)⁻¹) + ((c * x) * (e)⁻¹)) = v1b at *
    simp only [w1, w2, w4, w7, L.pow.pow_int, zpow_neg_one]
    generalize P.pow v0b (p) = yv0 at *
    generalize P.pow v0b (m) = yv1 at *
    generalize P.pow v1b (p) = yv2 at *
    generalize P.pow u0b (p) = yv3 at *
    rw [f0]
    field_simp

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (J : PowerIdentities I P) {F' : Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x"))
        (.pow (.var "d") (.int (-1))))), (.var "m")), ((.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1))))
        (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
        (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.conditions F' rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  apply rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_restricted_factors L (hB := hB)
  intro env hc
  simp only [AllConditionsHold, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, rule051FactorConditions, List.forall_mem_cons,
    List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hc ⊢
  exact ⟨hc.1, hc.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1⟩

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads], fun E _ => rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)
      (PowerIdentities.realWithHeads E)
    (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  have L := InterpretationLaws.realWithHeads E
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hc hx ⊢
  have hk1 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "d" := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q3.imp id fun h => (by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h)
  have hk2 : (∃ j : ℤ, env "p" = j) ∨ 0 < env "a" ∨ ¬∃ j : ℤ, env "m" = j := by
    obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
    exact q4.imp id fun h => h.imp (fun h => by
      have h := exprValue_pos_of_ln_defined_real h
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at h
      exact h) id
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := hc
  have hQ : (PowerExtension.realWithHeads E).powDefined (a + c * x ^ 2) p := by grind
  have hU : (PowerExtension.realWithHeads E).powDefined (d + e * x) m := by grind
  have k1 : a + c * x ^ 2 = d * ((1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹)) := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have k2 : d + e * x = d * (1 + e * x * d⁻¹) := by
    field_simp
  have k3 : (1 + e * x * d⁻¹) + d * a⁻¹ * (a * d⁻¹ + c * x * e⁻¹) = 2 := by
    field_simp
    first
      | linear_combination q1
      | linear_combination -q1
      | linear_combination x * q1
      | linear_combination -x * q1
  have hn := powDefined_of_mul_of_int_or_pos_real (E := E) (p := m) hU q2 k2
  have hz : ∀ j : ℤ, p = j → (PowerExtension.realWithHeads E).powDefined (1 + e * x * d⁻¹) p ∧
      (PowerExtension.realWithHeads E).powDefined (a * d⁻¹ + c * x * e⁻¹) p := fun j hj => by
    have h0 := right_ne_zero_of_mul (k1 ▸ (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ hQ)
    exact ⟨.inr ⟨left_ne_zero_of_mul h0, j, hj⟩, .inr ⟨right_ne_zero_of_mul h0, j, hj⟩⟩
  have hDV : (PowerExtension.realWithHeads E).powDefined (1 + e * x * d⁻¹) p ∧ (PowerExtension.realWithHeads E).powDefined
      (a * d⁻¹ + c * x * e⁻¹) p := by
    rcases hQ with h | ⟨-, j, hj⟩
    · rcases hk1 with ⟨j, hj⟩ | c0
      · exact hz j hj
      · rcases mul_pos_iff.1 ((mul_pos_iff_of_pos_left c0).1 (k1 ▸ h)) with ⟨u, v⟩ | ⟨u, v⟩
        · exact ⟨.inl u, .inl v⟩
        · rcases hk2 with ⟨j, hj⟩ | a0 | h2
          · exact hz j hj
          · have := mul_neg_of_pos_of_neg (mul_pos c0 (inv_pos.2 a0)) v
            linarith
          · rcases hU with h3 | ⟨-, h3⟩
            · have := mul_neg_of_pos_of_neg c0 u
              linarith
            · exact absurd h3 h2
    · exact hz j hj
  exact ⟨hn, hDV.1, hDV.2⟩

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hc'
  simp only [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "e") * ((env "d"))⁻¹) (by grind)).const_add (1)).congr
        fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting] at hv ⊢
      try grind,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := (env "c") * ((env "e"))⁻¹) (by grind)).const_add
        (((env "a") * ((env "d"))⁻¹))).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]
      try ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.heads]) rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_branch_cuts_thin_complex
      (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]))

end OSR.Rubi
