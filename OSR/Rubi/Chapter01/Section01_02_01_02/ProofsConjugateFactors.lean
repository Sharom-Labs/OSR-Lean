module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedConjugateFactors
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.LocallyConstantSquares
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-!
# Rubi section 1.2.1.2: a constant taken out of two powers, corrected

With `b = c d / e + a e / d`, the trinomial is `d (1 + e x / d) (a / d + c x / e)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {F' : Expr} {cs : List Condition} (hcs : ∀ env, AllConditionsHold I P env cs → AllConditionsHold I P env rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.conditions)
    (hB : RestrictedIntegrandHasValueAndPowers I P cs rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "m")),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))), (.var "p")),
        ((.app2 .add (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "x")) (.pow (.var "e") (.int (-1))))),
          (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" cs F' rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.result rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  replace hc := hcs env hc
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  generalize I.ext.fn "k" [p] = K at *
  obtain ⟨q1, q2, ⟨_, j, rfl⟩, d0, e0, -⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨y1, y2, z1⟩ := hz
  obtain ⟨g1, g2⟩ := L.take_constant (p := m) q2
    (show d + e * x = d * (1 + e * x * d⁻¹) by field_simp) h1 y1
  have eQ : a + b * x + c * x ^ 2 = d * (1 + e * x * d⁻¹) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination -x * q1
  have Q0 := L.pow.ne_zero _ _ h2
  have Y0 := L.pow.ne_zero _ _ y2
  have Z0 := L.pow.ne_zero _ _ z1
  have cc : ∀ {u : 𝕜}, P.powDefined u p → P.powDefined u (p + -1 * (j : 𝕜)) ∧
      P.pow u p = P.pow u (p + -1 * (j : 𝕜)) * u ^ j := fun {u} h => by
    have u0 := L.pow.ne_zero _ _ h
    obtain ⟨g, w⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := u) (p := p) (q := p) 1 0 (-j)
      (p + -1 * (j : 𝕜)) h h (by push_cast; ring)
    refine ⟨g, ?_⟩
    rw [w, zpow_one, zpow_zero, mul_one, zpow_neg, inv_mul_cancel_right₀ (zpow_ne_zero j u0)]
  obtain ⟨k1, w1⟩ := cc h2
  obtain ⟨k2, w2⟩ := cc y2
  obtain ⟨k3, w3⟩ := cc z1
  obtain ⟨k4, w4⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (u := d) (p := m) (q := m) 1 0 j (m + (j : 𝕜)) g1 g1
    (by push_cast; ring)
  obtain ⟨k5, w5⟩ := L.alg.add (1 + e * x * d⁻¹) m p y1 y2
  have oh : a * d⁻¹ + c * e⁻¹ * x = a * d⁻¹ + c * x * e⁻¹ := by ring
  rw [oh]
  have n1 := L.alg.ne_zero _ _ k1
  have n2 := L.alg.ne_zero _ _ k2
  have n3 := L.alg.ne_zero _ _ k3
  refine ⟨by simp_all, by simp_all, ?_, ?_⟩
  · have l := logarithmic_derivative_mul_sub_eq_zero (p + -1 * (j : 𝕜)) Y0 Z0 (z := (a + b * x + c * x ^ 2) * d⁻¹)
      (u' := e * d⁻¹) (v' := c * e⁻¹) (z' := (b + c * (2 * x)) * d⁻¹) (by rw [eQ]; field_simp) (by
        field_simp
        linear_combination -q1)
    have t : (b + c * (2 * x)) * d⁻¹ * ((a + b * x + c * x ^ 2) * d⁻¹)⁻¹ =
        (b + c * (2 * x)) * (a + b * x + c * x ^ 2)⁻¹ := by field_simp
    rw [t] at l
    linear_combination -l
  · rw [g2, w1, w5, w2, w3, w4, zpow_one, zpow_zero, mul_one, eQ, mul_zpow, mul_zpow, ← eQ]
    generalize P.pow (a + b * x + c * x ^ 2) (p + -1 * (j : 𝕜)) = X1 at *
    generalize P.pow (1 + e * x * d⁻¹) (p + -1 * (j : 𝕜)) = X2 at *
    generalize P.pow (a * d⁻¹ + c * x * e⁻¹) (p + -1 * (j : 𝕜)) = X3 at *
    field_simp

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.conditions rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.body rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected] at hc'
  obtain ⟨-, -, -, d0, e0, c0⟩ := hc'
  simp only [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected] at hv ⊢
      exact d0,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := env "e" * (env "d")⁻¹) (by grind)).const_add 1).congr
        fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected]
      ring⟩
  · exact ⟨hF.mono fun v hv => by
      slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected] at hv ⊢
      exact ⟨d0, e0⟩,
      (((HasNonzeroDerivativeNear.var t).const_mul (c := env "c" * (env "e")⁻¹) (by grind)).const_add
        (env "a" * (env "d")⁻¹)).congr fun v => by
      slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected]
      ring⟩

/-- Off the branch cuts of the new bases, over ℂ. -/
theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.heads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.heads]) rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun _ h => h)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected]))

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected.heads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_holds_off_all_cuts

theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected.heads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingCorrected .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_holds_off_all_cuts

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected.heads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected
      .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected.heads], fun E _ =>
    rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) (fun env h => ?_) (restrictedIntegrandHasValueAndPowers_real E _ _ [] _ fun env hc x hF hp => ?_)⟩
  · slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected] at h
    slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  have hx := hF.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected] at hc
  slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected] at hx
  slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  obtain ⟨q1, q2, -, d0, e0, -, q3⟩ := hc
  obtain ⟨h1, h2⟩ := hx
  have eY : d + e * x = d * (1 + e * x * d⁻¹) := by field_simp
  have eQ : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * x * e⁻¹) := by
    field_simp
    linear_combination -x * q1
  have y1 := powDefined_of_mul_of_int_or_pos_real (E := E) (p := m) h1 q2 eY
  have Q0 : a + b * x + c * x ^ 2 ≠ 0 := (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ h2
  have U0 := left_ne_zero_of_mul (eQ ▸ Q0)
  have Z0 := right_ne_zero_of_mul (eQ ▸ Q0)
  have Y0 := right_ne_zero_of_mul (eY ▸ U0)
  by_cases hp : ∃ i : ℤ, p = i
  · exact ⟨y1, .inr ⟨Y0, hp⟩, .inr ⟨Z0, hp⟩⟩
  have hm := q3.resolve_left hp
  have d1 := q2.resolve_left hm
  have u1 : 0 < d + e * x := h1.resolve_right fun h => hm h.2
  have y2 : 0 < 1 + e * x * d⁻¹ := y1.resolve_right fun h => hm h.2
  have Q1 : 0 < a + b * x + c * x ^ 2 := h2.resolve_right fun h => hp h.2
  exact ⟨y1, .inl y2, .inl (pos_of_mul_pos_right (eQ ▸ Q1) u1.le)⟩

theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected.heads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected .real :=
  rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected_holds_real

/-- Instance: `a = c = d = e = m = p = 1`, `b = 2`, at `x = 1`. -/
theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected.heads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected.heads]) (fun E => ?_) (.inl rfl)
    (fun E => rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (fun _ h => ?_)
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected])))
  · intro env hc x hx
    apply rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected_branch_cuts_thin_complex _ env _ x hx
    intro q hq
    apply hc q
    simp only [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected, rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected, List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
    tauto
  · slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected] at h
    slope_values [rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingCorrected]
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

theorem rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected.heads rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected_holds_off_all_cuts

/-- Instance: `a = c = d = e = m = p = 1`, `b = 2`, at `x = 1`. -/
theorem rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected.heads rubi01_02_01_02Rule042LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule050LinearPowerTimesQuadraticPowerRewritingNondegenerateCorrected_holds_off_all_cuts

end OSR.Rubi
