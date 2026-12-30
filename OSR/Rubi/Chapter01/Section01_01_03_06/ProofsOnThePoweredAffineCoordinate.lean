module

public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRule038
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.SubstitutionDomain

/-! # Use the powered affine form as the coordinate

The original substitution uses `v` and asks for `v^m` even when only
`u^m` is defined. Using `u` instead avoids the need to split the power
across the ratio of the two slopes. The three binomials keep their
original arguments expressed in the new coordinate. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use `y = u(x)`. Write `v(x) = (v₁/u₁)y` without distributing any powers. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate : CalculusRule :=
  let y := Expr.var "x"
  let u := Expr.app2 .add (.var "u0") (.app2 .mul (.var "u1") y)
  let invU := Expr.pow (.var "u1") (.int (-1))
  let v := Expr.app2 .mul (.app2 .mul (.var "v1") invU) y
  let bin (a b p : String) := Expr.pow
    (.app2 .add (.var a) (.app2 .mul (.var b) (.pow v (.var "n")))) (.var p)
  { rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution with
    id := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.id ++ "OnPoweredCoordinate"
    conditions := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.conditions.take 3
    result := .app2 .mul invU (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul
      (.pow y (.var "m")) (bin "a" "b" "p")) (bin "c" "d" "q")) (bin "e" "f" "r"))]
    substs := [("I1", u)] }

noncomputable def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate.heads : List HeadSemantics :=
  rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads

private theorem powered_coordinate_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate.conditions
      rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate.body
      rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate.result
      rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate.integrals
      rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hc hF ⊢
  simp only [List.take_succ_cons, List.take_zero] at hc
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "v0" = v0, env "v1" = v1, env "m" = m,
    env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at hc hF ⊢
  have hu : u1 ≠ 0 := hc.2.1
  have hvEq (x : 𝕜) : v1 * u1⁻¹ * (u0 + u1 * x) = v0 + v1 * x := by
    field_simp
    linear_combination hc.1
  have hD : ∀ x : 𝕜, HasStrictDerivAt (fun y => u0 + u1 * y) u1 x := fun x => by
    simpa using ((hasStrictDerivAt_id x).const_mul u1).const_add u0
  refine ⟨u1⁻¹, fun _ => u1, ?_⟩
  filter_upwards [hF] with x hx
  refine ⟨⟨hD x, hu⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact hu
  · rfl
  · simpa only [hvEq, hu, not_false_eq_true, true_and] using hx
  · rw [hvEq]
    field_simp

/-- Instance: `u=-x`, `v=x`, `m=1/2`, `n=2`; all binomial coefficients and
orders one. At `x=-1` the source and the new integrand are regular. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate_holds_real :
    rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate.HoldsForAllExponents .real :=
  powered_coordinate_holds InterpretationLaws.real


private def oppositeSlope (k : String) : ℝ :=
  if k = "u0" || k = "v0" then 0 else if k = "u1" then -1
  else if k = "m" then 1 / 2 else if k = "n" then 2 else 1

private theorem half_not_int (j : ℤ) : (1 / 2 : ℝ) ≠ j := by
  intro h
  have hj : ((2 * j : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; rw [← h]; ring
  have := Int.cast_injective hj
  omega

open OSR.FractionalPower.RealCounterexample

/-- The matched affine pair is proportional, with each slope nonzero. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten : CalculusRule :=
  { rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution with
    id := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.id ++ "AsWritten"
    conditions := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.conditions.take 3 }

/-- At `x=-1`, `u=-x` has a real square root, but the residual substitutes
`v=x` for the powered coordinate. The remaining coefficients and orders
are one except for the common binomial exponent `n=2`. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten_not_holds_real :
    ¬ rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten.HoldsForAllExponents .real := by
  intro hs
  let r := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real
    r.x r.conditions r.body r.result r.integrals r.substs at hs
  dsimp only [r, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hs
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined oppositeSlope (-1) ?_ ?_ ?_ hs
  · intro c hc
    simp [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hc
    rcases hc with rfl | rfl | rfl <;> real_defined [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution, oppositeSlope]
  · have hneg : ∀ᶠ x : ℝ in 𝓝 (-1), x < 0 := gt_mem_nhds (by norm_num)
    filter_upwards [hneg] with x hx
    have hB : 0 < 1 + x ^ 2 := by positivity
    real_defined [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution, oppositeSlope, hx, hB, Real.rpow_two]
    exact Or.inr ⟨hx.ne, 2, by norm_num⟩
  · real_defined [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution, oppositeSlope, Real.rpow_two, half_not_int]

/-- The powered-coordinate chart covers the full written real source range. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten []
      [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, oppositeSlope, -1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · intro c hc
      simp [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hc
      rcases hc with rfl | rfl | rfl <;>
        real_defined [CoverageReading.real, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution, oppositeSlope,
          PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
    · have hneg : ∀ᶠ x : ℝ in 𝓝 (-1), x < 0 := gt_mem_nhds (by norm_num)
      filter_upwards [hneg] with x hx
      have hB : 0 < 1 + x ^ 2 := by positivity
      real_defined [CoverageReading.real, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAsWritten, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution, oppositeSlope, hx, hB, Real.rpow_two,
        PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation]
      exact Or.inr ⟨hx.ne, 2, by norm_num⟩
  · intro E _ env t h
    refine ⟨rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionOnPoweredCoordinate, by simp, ?_, h.2⟩
    intro c hc
    exact h.1 c hc

end OSR.Rubi
