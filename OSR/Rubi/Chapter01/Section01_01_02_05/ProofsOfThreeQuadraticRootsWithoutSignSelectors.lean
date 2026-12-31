module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_05.StatedRules001To040
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-!
# Root quotients with no intercept-sign tests

At the written substituted point, the two normalized radicands multiply
positive source ratios by `a/c` and `a/e`. These multipliers need not be
positive under the release selectors. Instead divide the two source
radicands by the positive moving base, not by their intercepts.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace RealThreeQuadraticRoots

abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (e : Expr) := Expr.pow e (.int (-1))
abbrev squareExpr (e : Expr) := Expr.pow e (.int 2)
abbrev root (e : Expr) := Expr.app2 .root e (.int 2)
abbrev nz (s : String) := Condition.ne (v s) (.int 0)
abbrev written : List Condition := []

/-- This is `(c+d x²)/(a+b x²)` after substituting `y=x/√(a+b x²)`. -/
abbrev scaledQuad (c d : String) : Expr := add (mul (v c) (inv (v "a")))
  (mul (add (v d) (mul (.int (-1)) (mul (v c) (mul (v "b") (inv (v "a")))))) (squareExpr (v "x")))
abbrev inverseMovingQuad : Expr := mul (inv (v "a")) (add (.int 1) (mul (mul (.int (-1)) (v "b")) (squareExpr (v "x"))))
abbrev rootC := root (scaledQuad "c" "d")
abbrev rootE := root (scaledQuad "e" "f")

abbrev asPrinted (r : CalculusRule) : CalculusRule :=
  { r with id := r.id ++ "AsPrinted", conditions := written, offCutComplex := [] }

abbrev movingScaleRule (r : CalculusRule) (residual : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "WithMovingRadicalScale"
    conditions := [nz "a"]
    offCutComplex := []
    result := mul (inv (v "a")) (v "I1")
    integrals := [("I1", residual)]
    description := "Real root quotient using the moving radical scale" }

def sample (negFirst : Bool) : String → ℝ := fun k =>
  if k = "b" then 3 else if k = "d" ∨ k = "f" then 2
  else if k = (if negFirst then "c" else "e") then -1 else 1

theorem source_sample : ∀ᶠ x in 𝓝 (1 : ℝ),
    0 < 1 + 3 * x ^ 2 ∧ 0 < -1 + 2 * x ^ 2 ∧ 0 < 1 + 2 * x ^ 2 := by
  have hn : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < -1 + 2 * x ^ 2 :=
    (show ContinuousAt (fun x : ℝ => -1 + 2 * x ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
  exact hn.mono fun x hx => ⟨by positivity, hx, by positivity⟩

theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem moved_radical_eq {a b c d x : ℝ} (ha : a ≠ 0) (hA : 0 < a + b * x ^ 2) :
    c * a⁻¹ + (d + -1 * (c * (b * a⁻¹))) * ((x * (√(a + b * x ^ 2))⁻¹) ^ 2) =
      (c + d * x ^ 2) / (a + b * x ^ 2) := by
  rw [mul_pow, inv_pow, Real.sq_sqrt hA.le]
  field_simp [ha, hA.ne']; ring

theorem inverse_moving_eq {a b x : ℝ} (ha : a ≠ 0) (hA : 0 < a + b * x ^ 2) :
    a⁻¹ * (1 + -1 * b * (x * (√(a + b * x ^ 2))⁻¹) ^ 2) = (a + b * x ^ 2)⁻¹ := by
  rw [mul_pow, inv_pow, Real.sq_sqrt hA.le]
  field_simp [ha, hA.ne']; ring

/-- These are exactly the sign tests for the displayed normalized radicands
at any defined source point where the respective source radicand is positive. -/
theorem written_scaled_root_positive_iff {a c A C : ℝ} (hA : 0 < A) (hC : 0 < C) :
    0 < a*C*(c*A)⁻¹ ↔ 0 < a*c := by
  rw [show a*C*(c*A)⁻¹ = (a*c⁻¹)*(C*A⁻¹) by rw [mul_inv]; ring,
    mul_pos_iff_of_pos_right (mul_pos hC (inv_pos.mpr hA)), ← div_eq_mul_inv,
    div_pos_iff, mul_pos_iff]

end RealThreeQuadraticRoots

open RealThreeQuadraticRoots

local notation "r33" => rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution
local notation "r34" => rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution
local notation "r35" => rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution


def rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  asPrinted rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution

def rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

theorem rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted_independent_sign_witnesses_real :
    ∀ _ : Bool, ¬ (asPrinted r33).HoldsForAllExponentsWithHeads [] .real := by
  intro bad h
  let E : HeadInterpretation ℝ := HeadInterpretation.none
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := asPrinted rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution) rfl (sample bad) 1 ?_ ?_
    ((asPrinted rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution).integrals.head!) (by simp [asPrinted, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution, List.head!]) ?_
    (h.2 E (by simp [HeadInterpretation.Admits]))
  · cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution, written, nz, v, sample, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [source_sample] with x hx
    have hn : 1 ≤ 2 * x ^ 2 := by linarith [hx.2.1]
    have rp := (Real.rpow_pos_of_pos hx.1 (3/2 : ℝ)).ne'
    have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution, sample, E, Function.update, hx.1, hx.2.1, hx.2.2,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hn, root_eq, rp, hx.1.ne',
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2.1).ne', (Real.sqrt_pos.2 hx.2.2).ne']
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution, sample, E, List.head!, Function.update, root_eq, sqrt_four,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  asPrinted rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution

def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

theorem rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted_independent_sign_witnesses_real :
    ∀ _ : Bool, ¬ (asPrinted r34).HoldsForAllExponentsWithHeads [] .real := by
  intro bad h
  let E : HeadInterpretation ℝ := HeadInterpretation.none
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := asPrinted rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution) rfl (sample bad) 1 ?_ ?_
    ((asPrinted rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution).integrals.head!) (by simp [asPrinted, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution, List.head!]) ?_
    (h.2 E (by simp [HeadInterpretation.Admits]))
  · cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution, written, nz, v, sample, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [source_sample] with x hx
    have hn : 1 ≤ 2 * x ^ 2 := by linarith [hx.2.1]
    have rp := (Real.rpow_pos_of_pos hx.1 (3/2 : ℝ)).ne'
    have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution, sample, E, Function.update, hx.1, hx.2.1, hx.2.2,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hn, root_eq, rp, hx.1.ne',
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2.1).ne', (Real.sqrt_pos.2 hx.2.2).ne']
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution, sample, E, List.head!, Function.update, root_eq, sqrt_four,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

def rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted : CalculusRule :=
  asPrinted rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution

def rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted.heads : List HeadSemantics := []

theorem rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted_independent_sign_witnesses_real :
    ∀ _ : Bool, ¬ (asPrinted r35).HoldsForAllExponentsWithHeads [] .real := by
  intro bad h
  let E : HeadInterpretation ℝ := HeadInterpretation.none
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := asPrinted rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution) rfl (sample bad) 1 ?_ ?_
    ((asPrinted rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution).integrals.head!) (by simp [asPrinted, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution, List.head!]) ?_
    (h.2 E (by simp [HeadInterpretation.Admits]))
  · cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution, written, nz, v, sample, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [source_sample] with x hx
    have hn : 1 ≤ 2 * x ^ 2 := by linarith [hx.2.1]
    have rp := (Real.rpow_pos_of_pos hx.1 (3/2 : ℝ)).ne'
    have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution, sample, E, Function.update, hx.1, hx.2.1, hx.2.2,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hn, root_eq, rp, hx.1.ne',
      (Real.sqrt_pos.2 hx.1).ne', (Real.sqrt_pos.2 hx.2.1).ne', (Real.sqrt_pos.2 hx.2.2).ne']
  · have root_eq (u : ℝ) : FieldInterpretation.real.root u 2 = √u := rfl
    cases bad <;> real_defined [asPrinted, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution, sample, E, List.head!, Function.update, root_eq, sqrt_four,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

def rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale : CalculusRule :=
  movingScaleRule rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution (inv (mul rootC rootE))

def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale : CalculusRule :=
  movingScaleRule rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution (inv (mul (mul inverseMovingQuad rootC) rootE))

def rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale : CalculusRule :=
  movingScaleRule rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution (mul rootC (inv rootE))

local notation "w33" => rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale
local notation "w34" => rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale
local notation "w35" => rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale

/-- At `x=1`, the source radicands are positive, but one normalized
radicand in the written residual is `-1/4`. -/
theorem rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted.heads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted .real :=
  rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionAsPrinted_independent_sign_witnesses_real true

def rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale.heads rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale, movingScaleRule, rubi01_01_02_05Rule033OneOverThreeSqrtsOfQuadraticBinomialSubstitution, nz, v, inv, mul, root, squareExpr, add, scaledQuad, rootC, rootE,
    inverseMovingQuad] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have hAn := (InterpretationLawsNearPoint.realWithHeads E).eventually_quadratic_radicand_ne_zero
    (hF.mono fun x h => h.1.1.1) hc
  have hDeriv := L.eventually_hasStrictDerivAt_root_comp hAn
  refine ⟨a⁻¹, fun x => a * ((a + b*x^2)*√(a + b*x^2))⁻¹, ?_⟩
  filter_upwards [hF, hAn, hDeriv] with x h hA h'
  have pA := pos_of_rootDefined_real_of_ne_zero hA.2.1 hA.2.2
  have hden := h.2
  have pC := pos_of_sqrt_ne (right_ne_zero_of_mul (left_ne_zero_of_mul hden))
  have pE := pos_of_sqrt_ne (right_ne_zero_of_mul hden)
  have pE' : 0 < (e + f * x ^ 2) / (a + b * x ^ 2) := div_pos pE pA
  have zE := moved_radical_eq (c := e) (d := f) hc pA
  have zC := moved_radical_eq (c := c) (d := d) hc pA
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rd (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u :=
    real_rootDefined_iff u
  have hY := hasStrictDerivAt_div_root_quadratic (a := a) (b := b) (v := x)
    (r := fun w => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * w ^ 2) 2) h'
  have ha' := (Real.sqrt_pos.2 pA).ne'
  have rE' := (Real.sqrt_pos.2 pE').ne'
  have pC' : 0 < (c + d * x ^ 2) / (a + b * x ^ 2) := div_pos pC pA
  have rC' := (Real.sqrt_pos.2 pC').ne'
  simp only [rv, rd, zC, zE, inverse_moving_eq hc pA]
  refine ⟨⟨by simp [ha', pA.le], hY, mul_ne_zero hc (inv_ne_zero (mul_ne_zero pA.ne' ha'))⟩,
    ⟨hc, trivial⟩, by simp [hc, pE'.le, pC'.le, rE', rC', pA.ne'], ?_⟩
  rw [Real.sqrt_div pC.le, Real.sqrt_div pE.le]
  have hsq := Real.sq_sqrt pA.le
  have hRC := (Real.sqrt_pos.2 pC).ne'
  have hRE := (Real.sqrt_pos.2 pE).ne'
  rw [← hsq, Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp

/-- At `x=1`, the source radicands are positive, but one normalized
radicand in the written residual is `-1/4`. -/
theorem rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted.heads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted .real :=
  rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionAsPrinted_independent_sign_witnesses_real true

def rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale.heads rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitutionWithMovingRadicalScale, movingScaleRule, rubi01_01_02_05Rule034SqrtQuadraticBinomialOverTwoSqrtsOfQuadraticBinomialSubstitution, nz, v, inv, mul, root, squareExpr, add, scaledQuad, rootC, rootE,
    inverseMovingQuad] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have hAn := (InterpretationLawsNearPoint.realWithHeads E).eventually_quadratic_radicand_ne_zero
    (hF.mono fun x h => h.1) hc
  have hDeriv := L.eventually_hasStrictDerivAt_root_comp hAn
  refine ⟨a⁻¹, fun x => a * ((a + b*x^2)*√(a + b*x^2))⁻¹, ?_⟩
  filter_upwards [hF, hAn, hDeriv] with x h hA h'
  have pA := pos_of_rootDefined_real_of_ne_zero hA.2.1 hA.2.2
  have hden := h.2.2
  have pC := pos_of_sqrt_ne (left_ne_zero_of_mul hden)
  have pE := pos_of_sqrt_ne (right_ne_zero_of_mul hden)
  have pE' : 0 < (e + f * x ^ 2) / (a + b * x ^ 2) := div_pos pE pA
  have zE := moved_radical_eq (c := e) (d := f) hc pA
  have zC := moved_radical_eq (c := c) (d := d) hc pA
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rd (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u :=
    real_rootDefined_iff u
  have hY := hasStrictDerivAt_div_root_quadratic (a := a) (b := b) (v := x)
    (r := fun w => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * w ^ 2) 2) h'
  have ha' := (Real.sqrt_pos.2 pA).ne'
  have rE' := (Real.sqrt_pos.2 pE').ne'
  have pC' : 0 < (c + d * x ^ 2) / (a + b * x ^ 2) := div_pos pC pA
  have rC' := (Real.sqrt_pos.2 pC').ne'
  simp only [rv, rd, zC, zE, inverse_moving_eq hc pA]
  refine ⟨⟨by simp [ha', pA.le], hY, mul_ne_zero hc (inv_ne_zero (mul_ne_zero pA.ne' ha'))⟩,
    ⟨hc, trivial⟩, by simp [hc, pE'.le, pC'.le, rE', rC', pA.ne'], ?_⟩
  rw [Real.sqrt_div pC.le, Real.sqrt_div pE.le]
  have hsq := Real.sq_sqrt pA.le
  have hRC := (Real.sqrt_pos.2 pC).ne'
  have hRE := (Real.sqrt_pos.2 pE).ne'
  rw [← hsq, Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp

/-- At `x=1`, the source radicands are positive, but one normalized
radicand in the written residual is `-1/4`. -/
theorem rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted.heads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted .real :=
  rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionAsPrinted_independent_sign_witnesses_real true

def rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale.heads rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitutionWithMovingRadicalScale, movingScaleRule, rubi01_01_02_05Rule035ThreeQuadraticBinomialPowersSubstitution, nz, v, inv, mul, root, squareExpr, add, scaledQuad, rootC, rootE,
    inverseMovingQuad] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have hAn := (InterpretationLawsNearPoint.realWithHeads E).eventually_quadratic_radicand_ne_zero
    (hF.mono fun x h => (L.pow_three_halves_eq_mul_root h.2.1.1).1) hc
  have hDeriv := L.eventually_hasStrictDerivAt_root_comp hAn
  refine ⟨a⁻¹, fun x => a * ((a + b*x^2)*√(a + b*x^2))⁻¹, ?_⟩
  filter_upwards [hF, hAn, hDeriv] with x h hA h'
  have pA := pos_of_rootDefined_real_of_ne_zero hA.2.1 hA.2.2
  have hden := h.2.2
  have pC : 0 ≤ c + d * x ^ 2 := (real_rootDefined_iff _).mp h.1
  have pE := pos_of_sqrt_ne (right_ne_zero_of_mul hden)
  have hpow := (L.pow_three_halves_eq_mul_root h.2.1.1).2.2.1
  have pE' : 0 < (e + f * x ^ 2) / (a + b * x ^ 2) := div_pos pE pA
  have zE := moved_radical_eq (c := e) (d := f) hc pA
  have zC := moved_radical_eq (c := c) (d := d) hc pA
  have rv (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rd (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u :=
    real_rootDefined_iff u
  have hY := hasStrictDerivAt_div_root_quadratic (a := a) (b := b) (v := x)
    (r := fun w => (FieldInterpretation.real.withHeadInterpretation E).root (a + b * w ^ 2) 2) h'
  have ha' := (Real.sqrt_pos.2 pA).ne'
  have rE' := (Real.sqrt_pos.2 pE').ne'
  have pC' : 0 ≤ (c + d * x ^ 2) / (a + b * x ^ 2) := div_nonneg pC pA.le
  simp only [rv, rd, zC, zE, inverse_moving_eq hc pA]
  refine ⟨⟨by simp [ha', pA.le], hY, mul_ne_zero hc (inv_ne_zero (mul_ne_zero pA.ne' ha'))⟩,
    ⟨hc, trivial⟩, by simp [hc, pE'.le, pC', rE', pA.ne'], ?_⟩
  rw [Real.sqrt_div pC, Real.sqrt_div pE.le, hpow, rv]
  have hsq := Real.sq_sqrt pA.le
  have hRE := (Real.sqrt_pos.2 pE).ne'
  rw [← hsq, Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp

end OSR.Rubi
