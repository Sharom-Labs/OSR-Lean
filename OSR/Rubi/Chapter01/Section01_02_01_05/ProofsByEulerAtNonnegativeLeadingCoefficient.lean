module

public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsOfWrittenQuadraticQuotientSubstitutions
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.EulerSubstitutions
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Euler rationalization without a real discriminant root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

namespace LeadingRootEuler

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev squareExpr (X : Expr) := X.pow (z 2)
abbrev inv (X : Expr) := X.pow (z (-1))
abbrev sqrt (X : Expr) := Expr.app2 .root X (z 2)
abbrev poly (a b c : String) (X : Expr) := add (add (v a) (mul (v b) X)) (mul (v c) (squareExpr X))
abbrev discriminant := add (squareExpr (v "e")) (mul (mul (mul (z (-1)) (z 4)) (v "d")) (v "f"))
abbrev leadingRoot := sqrt (v "f")
abbrev coordinate := add (mul leadingRoot (v "x")) (sqrt (poly "d" "e" "f" (v "x")))
abbrev w (Y : Expr) := add (v "e") (mul (mul (z 2) leadingRoot) Y)
abbrev inverseCoordinate (Y : Expr) := mul (add (mul (z (-1)) (v "d")) (squareExpr Y)) (inv (w Y))
abbrev transformed (Y : Expr) := mul (inverseCoordinate Y) (inv (mul (poly "a" "b" "c" (inverseCoordinate Y)) (w Y)))

end LeadingRootEuler
open LeadingRootEuler

/-- Take the square root of the leading coefficient, not the discriminant.
    The inverse coordinate and Jacobian yield a rational residual. -/
def rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionByLeadingRootEuler : CalculusRule :=
  { rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted with
    id := rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution.id ++ "ByLeadingRootEuler"
    conditions := [.ge (v "f") (z 0), .ne discriminant (z 0)]
    result := mul (z 2) (v "I1")
    integrals := [("I1", transformed (v "x"))]
    substs := [("I1", coordinate)] }

theorem rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionByLeadingRootEuler_holds_real : rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionByLeadingRootEuler.HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simp only [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionByLeadingRootEuler, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, CalculusRule.HoldsOffAllCuts]
  let L := InterpretationLaws.real
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t ht => ?_
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let Q (u : ℝ) := d + e*u + f*u^2
  let U (u : ℝ) := env "a" + env "b"*u + env "c"*u^2
  have hcond : 0 ≤ f ∧ e^2 - 4*d*f ≠ 0 := by
    have h := hc
    simp only [discriminant, squareExpr, add, mul, v, z] at h
    read_rule at h
    norm_num [FieldInterpretation.real, f, e, d] at h ⊢
    refine ⟨h.1.elim le_of_lt (fun h => h.symm.le), fun hz => h.2 ?_⟩
    linear_combination hz
  obtain ⟨hf, hdisc⟩ := hcond
  let Y (u : ℝ) := √f*u + √(Q u)
  let J (u : ℝ) := √f + (e + 2*f*u)*(2*√(Q u))⁻¹
  refine ⟨2, J, ?_⟩
  filter_upwards [ht] with u hu
  have hUQ : U u * √(Q u) ≠ 0 := by
    have h := hu.1
    read_rule at h
    simpa [U, Q, d, e, f, real_root_two] using h.2
  have hU := left_ne_zero_of_mul hUQ
  have hR := right_ne_zero_of_mul hUQ
  have hQ := Real.sqrt_ne_zero'.1 hR
  obtain ⟨hw, hInv, _, hJac⟩ := euler_substitution_of_sqrt_leading_coefficient
    hdisc (Real.sq_sqrt hf) (Real.sq_sqrt hQ.le) hR (rfl : Y u = _)
  have hJ : J u ≠ 0 := by
    intro hz
    change √f + (e + 2*f*u)*(2*√(Q u))⁻¹ = 0 at hz
    rw [hz, mul_zero] at hJac
    norm_num at hJac
  have hd : HasStrictDerivAt Q (e + 2*f*u) u := by
    have H := ((hasStrictDerivAt_id u).const_mul e).const_add d |>.add
      (((hasStrictDerivAt_id u).fun_pow 2).const_mul f)
    exact H.congr_deriv (by simp; ring)
  have hS : HasStrictDerivAt (fun x => √(Q x)) ((e + 2*f*u)*(2*√(Q u))⁻¹) u :=
    ((Real.hasStrictDerivAt_sqrt hQ.ne').comp u hd).congr_deriv (by simp [div_eq_mul_inv, mul_comm])
  have hD : HasStrictDerivAt Y (J u) u := by
    simpa [Y, J] using ((hasStrictDerivAt_id u).const_mul (√f)).fun_add hS
  simp only [transformed, inverseCoordinate, coordinate, w, poly, leadingRoot, inv, sqrt, squareExpr, mul, add, z, v]
  read_rule
  simp only [real_root_two, real_root_defined_two]
  let X := (-1*d + (Y u)^2)*(e + 2*√f*(Y u))⁻¹
  have hX : X = u := hInv
  refine ⟨⟨⟨hf, hQ.le⟩, hD, hJ⟩, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hf | exact hw | exact (show U X * (e + 2*√f*(Y u)) ≠ 0 by rw [hX]; exact mul_ne_zero hU hw)
  · change u * (U u * √(Q u))⁻¹ = 2 * (X * (U X * (e + 2*√f*(Y u)))⁻¹ * J u)
    rw [hX, mul_inv, mul_inv]
    calc
      _ = u * ((U u)⁻¹ * (√(Q u))⁻¹) * 1 := by ring
      _ = _ := by
        change 2 * (√(Q u) * (e + 2*√f*(Y u))⁻¹ * J u) = 1 at hJac
        rw [← hJac]
        field_simp [hR]


/-- If the leading coefficient does not have a real root, a positive value
    of the quadratic forces its discriminant to have a real root. -/
private theorem nonnegative_discriminant_of_negative_leading {d e f u : ℝ}
    (hf : f < 0) (hQ : 0 ≤ d + e*u + f*u^2) : 0 ≤ e^2 - 4*d*f := by
  have h := mul_nonneg (show 0 ≤ -4*f by linarith) hQ
  nlinarith [sq_nonneg (e + 2*f*u)]

theorem rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted [] [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionByLeadingRootEuler, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution] .real := by
  let env : String → ℝ := fun _ => 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, env, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads]
  · have hQ : ∀ᶠ u : ℝ in 𝓝 0, 0 < 1 + u + u^2 :=
      (show ContinuousAt (fun u : ℝ => 1 + u + u^2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hQ] with u hu
    real_defined [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, CoverageReading.real, env, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, Function.update, hu, hu.ne', (Real.sqrt_pos.2 hu).ne']
  · intro E _ env t ht
    by_cases hf : 0 ≤ env "f"
    · refine ⟨rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionByLeadingRootEuler, by simp, ?_, ht.2⟩
      intro c hc
      simp only [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionByLeadingRootEuler, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · have h : 0 < env "f" ∨ env "f" = 0 := lt_or_eq_of_le hf |>.imp id Eq.symm
        real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads, v, z, h]
      · apply ht.1
        simp [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, discriminant, squareExpr, z, mul, add]
    · have hQ : 0 ≤ env "d" + env "e"*t + env "f"*t^2 := by
        have h := ht.2.self_of_nhds
        real_defined [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, CoverageReading.real, Function.update, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads] at h
        exact h.1
      have hdisc := nonnegative_discriminant_of_negative_leading (lt_of_not_ge hf) hQ
      refine ⟨rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, by simp, ?_, ht.2⟩
      intro c hc
      simp only [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with h | h | h | h | rfl
      · exact ht.1 c (by simp [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, h])
      · exact ht.1 c (by simp [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, h])
      · exact ht.1 c (by simp [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, h])
      · exact ht.1 c (by simp [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, h])
      · real_defined [CoverageReading.real, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads]
        nlinarith only [hdisc]

end OSR.Rubi
