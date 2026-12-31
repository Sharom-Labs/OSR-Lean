module

public import OSR.Rubi.Chapter01.Section01_01_02_05.ProofsOfThreeQuadraticRootsWithoutSignSelectors
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # A monomial scale in the three-quadratic root substitutions

When `a=0` the printed coordinate is locally constant. The source
requires `b*x²>0`, so normalize instead by `y=√b*x` on both real intervals.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology
open RealThreeQuadraticRoots

namespace ThreeQuadraticMonomialScale

abbrev scaleRoot := root (v "b")
abbrev y := v "x"
abbrev scaled (c d : String) := add (v c) (mul (mul (v d) (inv (v "b"))) (squareExpr y))
abbrev monomialChart (r : CalculusRule) (residual : Expr) (extra : List Condition := []) : CalculusRule :=
  {r with
    id := r.id ++ "WithMonomialRadicalScale"
    conditions := .eq (v "a") (.int 0) :: extra
    result := mul (inv scaleRoot) (v "I1")
    integrals := [("I1", residual)]
    substs := [("I1", mul scaleRoot y)]
    offCutComplex := []}

theorem monomial_scale_eq {b : ℝ} (hb : 0 < b) (x : ℝ) : (√b * x)^2 = b*x^2 := by
  rw [mul_pow, Real.sq_sqrt hb.le]

theorem normalized_other_eq {b : ℝ} (hb : 0 < b) (c d x : ℝ) :
    c + d * b⁻¹ * (√b * x)^2 = c + d*x^2 := by
  rw [monomial_scale_eq hb]; field_simp

end ThreeQuadraticMonomialScale

open ThreeQuadraticMonomialScale

/-- Use the scaled linear coordinate when the first quadratic is a monomial. -/
def rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale : CalculusRule :=
  monomialChart rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution (inv (mul (mul (root (squareExpr y)) (root (scaled "c" "d"))) (root (scaled "e" "f"))))

def rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale.heads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale, monomialChart, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution,
    scaleRoot, y, scaled, v, inv, mul, root, squareExpr, add] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have ha : a = 0 := hc
  subst a
  simp only [zero_add] at hF ⊢
  refine ⟨(√b)⁻¹, fun _ => √b, ?_⟩
  filter_upwards [hF] with x h
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rd (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u :=
    real_rootDefined_iff u
  have h0 : b*x^2 ≠ 0 := by
    intro hh
    have hroot := left_ne_zero_of_mul (left_ne_zero_of_mul h.2)
    exact hroot (by rw [rv, hh, Real.sqrt_zero])
  have bp := pos_of_rootDefined_real_of_ne_zero h.1.1.1 h0
  have hb : 0 < b := pos_of_mul_pos_left bp (sq_nonneg x)
  have rb : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have hY : HasStrictDerivAt (fun w : ℝ => √b * w) (√b) x := by
    simpa using (hasStrictDerivAt_id x).const_mul (√b)
  have cancel (u v : ℝ) : u + v*b⁻¹*(b*x^2) = u + v*x^2 := by field_simp [hb.ne']
  simp only [rv, rd, monomial_scale_eq hb, cancel]
  refine ⟨⟨hb.le, hY, rb⟩, ⟨⟨hb.le, rb⟩, trivial⟩, ?_, ?_⟩
  · simpa only [rd, rv, hb.ne', not_false_eq_true, true_and] using h
  · field_simp

/-- Use the scaled linear coordinate when the first quadratic is a monomial. -/
def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale : CalculusRule :=
  monomialChart rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution (mul (root (squareExpr y)) (inv (mul (root (scaled "c" "d")) (root (scaled "e" "f")))))
    [nz "b"]

def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale.heads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale, monomialChart, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution,
    scaleRoot, y, scaled, v, inv, mul, root, squareExpr, add] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have ha : a = 0 := hc.1
  subst a
  simp only [zero_add] at hF ⊢
  refine ⟨(√b)⁻¹, fun _ => √b, ?_⟩
  filter_upwards [hF] with x h
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rd (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u :=
    real_rootDefined_iff u
  have hb : 0 < b := by
    by_contra! hn
    have hbneg : b < 0 := lt_of_le_of_ne hn hc.2
    have e : (fun u : ℝ => u) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hF] with u hu
      have hp := (real_rootDefined_iff _).mp hu.1
      by_contra h0
      exact (not_lt_of_ge hp) (mul_neg_of_neg_of_pos hbneg (sq_pos_of_ne_zero h0))
    have h' := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq e
    exact zero_ne_one (h'.unique (hasDerivAt_id t))
  have rb : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have hY : HasStrictDerivAt (fun w : ℝ => √b * w) (√b) x := by
    simpa using (hasStrictDerivAt_id x).const_mul (√b)
  have cancel (u v : ℝ) : u + v*b⁻¹*(b*x^2) = u + v*x^2 := by field_simp [hb.ne']
  simp only [rv, rd, monomial_scale_eq hb, cancel]
  refine ⟨⟨hb.le, hY, rb⟩, ⟨⟨hb.le, rb⟩, trivial⟩, ?_, ?_⟩
  · simpa only [rd, rv, hb.ne', not_false_eq_true, true_and] using h
  · field_simp

/-- Use the scaled linear coordinate when the first quadratic is a monomial. -/
def rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale : CalculusRule :=
  monomialChart rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution (mul (root (scaled "c" "d")) (inv (mul (Expr.pow (squareExpr y) (mul (.int 3) (inv (.int 2)))) (root (scaled "e" "f")))))

def rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale.heads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale, monomialChart, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution,
    scaleRoot, y, scaled, v, inv, mul, root, squareExpr, add] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  subst a
  simp only [zero_add] at hF ⊢
  refine ⟨(√b)⁻¹, fun _ => √b, ?_⟩
  filter_upwards [hF] with x h
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rd (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u :=
    real_rootDefined_iff u
  have hpow := left_ne_zero_of_mul h.2.2
  have h0 : b*x^2 ≠ 0 := by
    intro hh
    apply hpow
    rw [hh]
    change (0 : ℝ) ^ (3 * 2⁻¹ : ℝ) = 0
    exact Real.zero_rpow (by norm_num)
  have bp := pos_of_rootDefined_real_of_ne_zero (L.pow_three_halves_eq_mul_root h.2.1.1).1 h0
  have hb : 0 < b := pos_of_mul_pos_left bp (sq_nonneg x)
  have rb : √b ≠ 0 := (Real.sqrt_pos.2 hb).ne'
  have hY : HasStrictDerivAt (fun w : ℝ => √b * w) (√b) x := by
    simpa using (hasStrictDerivAt_id x).const_mul (√b)
  have cancel (u v : ℝ) : u + v*b⁻¹*(b*x^2) = u + v*x^2 := by field_simp [hb.ne']
  simp only [rv, rd, monomial_scale_eq hb, cancel]
  refine ⟨⟨hb.le, hY, rb⟩, ⟨⟨hb.le, rb⟩, trivial⟩, ?_, ?_⟩
  · simpa only [rd, rv, hb.ne', not_false_eq_true, true_and] using h
  · field_simp

/-- When both coefficients vanish, keep the original domain and return zero. -/
def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand : CalculusRule :=
  {rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution with
    id := rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution.id ++ "AtZeroRadicand"
    conditions := [.eq (v "a") (.int 0), .eq (v "b") (.int 0)]
    shape := .antideriv
    result := .int 0
    integrals := []
    substs := []
    offCutComplex := []}

def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand.heads : List HeadSemantics := []

theorem rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand.heads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand.heads], fun E _ env hc t _ => ?_⟩
  have ha := hc (.eq (v "a") (.int 0)) (by simp [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand])
  have hb := hc (.eq (v "b") (.int 0)) (by simp [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand, v])
  read_rule at ha
  read_rule at hb
  have r0 : (FieldInterpretation.real.withHeadInterpretation E).root 0 2 = 0 := Real.sqrt_zero
  refine ⟨.of_forall fun _ => trivial, ?_⟩
  simpa [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution,
    evalWithPowers, Function.update, ha, hb, r0] using hasDerivAt_const t (0 : ℝ)

/-- The source needs no sign tests on its intercepts. -/
theorem rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted.heads [rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample false, 1, by simp [HeadInterpretation.Admits, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted.heads], ?_, ?_⟩, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · intro c hc
    simp [rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted, asPrinted, written] at hc
  · simp only [CoverageReading.real]
    filter_upwards [source_sample] with x hx
    have hn : 1 ≤ 2 * x ^ 2 := by linarith [hx.2.1]
    have rp := (Real.rpow_pos_of_pos hx.1 (3/2 : ℝ)).ne'
    have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    real_defined [rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted, asPrinted, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution, sample, E, Function.update,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hn, root_eq, rp, hx.1.ne', hx.1, hx.2.1, hx.2.2,
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2.1).ne', (Real.sqrt_pos.2 hx.2.2).ne']
  · intro G _ env t h
    by_cases ha : env "a" = 0
    · refine ⟨rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale, by simp, ?_, h.2⟩
      simpa [CoverageReading.real, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale, monomialChart, v,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha
    · refine ⟨rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale, by simp, ?_, h.2⟩
      simpa [CoverageReading.real, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale, movingScaleRule, nz, v,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha

/-- The source needs no sign tests on its intercepts. -/
theorem rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted.heads [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample false, 1, by simp [HeadInterpretation.Admits, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted.heads], ?_, ?_⟩, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · intro c hc
    simp [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted, asPrinted, written] at hc
  · simp only [CoverageReading.real]
    filter_upwards [source_sample] with x hx
    have hn : 1 ≤ 2 * x ^ 2 := by linarith [hx.2.1]
    have rp := (Real.rpow_pos_of_pos hx.1 (3/2 : ℝ)).ne'
    have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    real_defined [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted, asPrinted, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution, sample, E, Function.update,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hn, root_eq, rp, hx.1.ne', hx.1, hx.2.1, hx.2.2,
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2.1).ne', (Real.sqrt_pos.2 hx.2.2).ne']
  · intro G _ env t h
    by_cases ha : env "a" = 0
    · by_cases hb : env "b" = 0
      · refine ⟨rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand, by simp, ?_, ?_⟩
        · simpa [CoverageReading.real, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAtZeroRadicand, v, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using And.intro ha hb
        · exact h.2
      · refine ⟨rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale, by simp, ?_, h.2⟩
        simpa [CoverageReading.real, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMonomialRadicalScale, monomialChart, nz, v,
          ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using And.intro ha hb
    · refine ⟨rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale, by simp, ?_, h.2⟩
      simpa [CoverageReading.real, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale, movingScaleRule, nz, v,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha

/-- The source needs no sign tests on its intercepts. -/
theorem rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted.heads [rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample false, 1, by simp [HeadInterpretation.Admits, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted.heads], ?_, ?_⟩, ?_⟩
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · intro c hc
    simp [rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted, asPrinted, written] at hc
  · simp only [CoverageReading.real]
    filter_upwards [source_sample] with x hx
    have hn : 1 ≤ 2 * x ^ 2 := by linarith [hx.2.1]
    have rp := (Real.rpow_pos_of_pos hx.1 (3/2 : ℝ)).ne'
    have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    real_defined [rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted, asPrinted, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution, sample, E, Function.update,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hn, root_eq, rp, hx.1.ne', hx.1, hx.2.1, hx.2.2,
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2.1).ne', (Real.sqrt_pos.2 hx.2.2).ne']
  · intro G _ env t h
    by_cases ha : env "a" = 0
    · refine ⟨rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale, by simp, ?_, h.2⟩
      simpa [CoverageReading.real, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMonomialRadicalScale, monomialChart, v,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha
    · refine ⟨rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale, by simp, ?_, h.2⟩
      simpa [CoverageReading.real, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale, movingScaleRule, nz, v,
        ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha

end OSR.Rubi
