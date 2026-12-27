module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules004To075AndVersion4_16Rules018To118
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Real powers of the square quadratic

On `b² = 4ac`, the residual power has the absolute base `|b/2 + c x|`.
The constant multiplier carries the sign of `c`; neither the exponent test
nor the auxiliary integer part is needed.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem scaled_square_real_power {c z p : ℝ} (hc : c ≠ 0)
    (h : RealPowerIsDefined (c⁻¹ * z ^ 2) p) :
    RealPowerIsDefined c⁻¹ p ∧ RealPowerIsDefined |z| (2 * p) ∧
      (c⁻¹ * z ^ 2) ^ p = c⁻¹ ^ p * |z| ^ (2 * p) := by
  have hz := (pow_ne_zero_iff (by decide : 2 ≠ 0)).1 (right_ne_zero_of_mul h.ne_zero)
  have eh : (z ^ 2) ^ p = |z| ^ (2 * p) := by
    rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  refine ⟨?_, .inl (abs_pos.2 hz), ?_⟩
  · rcases h with hp | ⟨-, j, hj⟩
    · exact .inl (pos_of_mul_pos_left hp (sq_nonneg z))
    · exact .inr ⟨inv_ne_zero hc, j, hj⟩
  · rcases h with hp | ⟨-, j, rfl⟩
    · rw [Real.mul_rpow (pos_of_mul_pos_left hp (sq_nonneg z)).le (sq_nonneg _), eh]
    · rw [← eh, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]

private theorem square_quadratic_identity {a b c x : ℝ} (hc : c ≠ 0) (h : b ^ 2 + -4 * a * c = 0) :
    a + b * x + c * x ^ 2 = c⁻¹ * (b * 2⁻¹ + c * x) ^ 2 := by
  field_simp
  linear_combination -h

/-- RUBI 1.2.1.2 #18, with the absolute square factor for arbitrary real exponents. -/
def rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2))
        (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0), .ne (.var "c") (.int 0)]
    result := .app2 .mul (.pow (.pow (.var "c") (.int (-1))) (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))
      (.pow (.app1 .abs (.app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
        (.app2 .mul (.var "c") (.var "x")))) (.app2 .mul (.int 2) (.var "p"))))]
    description := "RUBI 1.2.1.2 #18, absolute square factor" }

def rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare.heads : List HeadSemantics := []

set_option linter.unusedSimpArgs false in
theorem rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare_holds_real :
    rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare.HoldsForAllExponentsWithHeads
      rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc _ _ =>
    ⟨(env "c")⁻¹ ^ env "p", .of_forall fun x h => ?_⟩
  simp only [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare,
    rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting] at hc h ⊢
  read_rule at hc h ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, realWithHeads_pow, pow_defined_iff_real,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, zpow_neg_one] at h ⊢
  have hq := square_quadratic_identity hc.2 hc.1 (x := x)
  rw [hq] at h ⊢
  obtain ⟨ha, hb, he⟩ := scaled_square_real_power hc.2 h.2
  refine ⟨⟨h.1, hb⟩, ⟨hc.2, ha⟩, ?_⟩
  rw [he]
  ring

private noncomputable def absoluteSquareSample : String → ℝ
  | "a" => 4
  | "b" => -4
  | "m" => 0
  | "p" => 1 / 4
  | _ => 1

/-- At `x=1` the quadratic is 1 but its unsquared factor is -1. With `p=1/4`
the printed residual takes the square root of that negative number. -/
private theorem absolute_square_quadratic_applies_real :
    let I := FieldInterpretation.real.withHeadInterpretation (HeadInterpretation.none (α := ℝ))
    let P := PowerExtension.realWithHeads (HeadInterpretation.none (α := ℝ))
    let env := absoluteSquareSample
    let r := rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body ∧ evalWithPowers I P env r.body = 1 ∧
      ¬ DefinedWithPowers I P env rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.integrals.head!.2 := by
  have hh : ¬ ∃ j : ℤ, (1 / 2 : ℝ) = j := by
    rintro ⟨j, hj⟩
    have h₁ : (0 : ℝ) < (j : ℝ) := by linarith
    have h₂ : (j : ℝ) < 1 := by linarith
    exact (not_lt_of_ge (Int.add_one_le_of_lt (show 0 < j by exact_mod_cast h₁))) (by exact_mod_cast h₂)
  simp only [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare,
    rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting, List.head!_cons,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [absoluteSquareSample, realWithHeads_pow, pow_defined_iff_real, RealPowerIsDefined, hh]

def squareLinearBase : Expr :=
  .app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "c") (.var "x"))

def squareQuadraticBase : Expr :=
  .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))

def squareLinearExponent : Expr := .app2 .mul (.int 2) (.var "p")

/-- On each complex branch of the linear power, the quotient of the quadratic
power by the linear power is locally constant for any exponents. -/
def rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare with
    id := "integration.rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare"
    result := .app2 .mul (.app2 .mul (.pow squareQuadraticBase (.var "p"))
      (.pow (.pow squareLinearBase squareLinearExponent) (.int (-1)))) (.var "I1")
    integrals := rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.integrals
    offCutComplex := [squareLinearBase]
    description := "RUBI 1.2.1.2 #18, linear square on each complex branch" }

def rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare.heads : List HeadSemantics := []

private theorem linear_square_holds_at {E : HeadInterpretation ℂ} :
    let r := rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" r.conditions (undefinedOnBranchCutsOf r.body r.offCutComplex) r.result r.integrals := by
  dsimp only
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives
    (restrictedIntegrandHasValueAndPowers_complex E _ _ _ [] [(squareLinearBase, squareLinearExponent)] (by simp [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare]))
    _ (by rfl) (by decide) fun env hc x hn hz => ?_
  have hf := hn.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting, squareLinearBase, squareLinearExponent, squareQuadraticBase] at hc hf hz ⊢
  slope_values [squareLinearBase] at hc hf hz ⊢
  have e : env "a" + env "b" * x + env "c" * x ^ 2 = (env "c")⁻¹ * (env "b" * 2⁻¹ + env "c" * x) ^ 2 := by
    field_simp [hc.2]
    linear_combination -hc.1
  have h0 := L.pow.ne_zero _ _ hf.2
  have h1 := L.pow.ne_zero _ _ hz
  have h2 := L.alg.ne_zero _ _ hz
  refine ⟨⟨hz, hf.1⟩, ⟨⟨h0, hf.2⟩, h1, hz⟩, ?_, ?_⟩
  · rw [e]
    field_simp [hc.2, h1]
    ring
  · generalize (PowerExtension.complexWithHeads E).pow (env "b" * 2⁻¹ + env "c" * x) (2 * env "p") = w at h2 ⊢
    field_simp [h2]

/-- The only additional excluded points are on the cut of `b/2 + cx`. -/
theorem rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare_holds_complex :
    rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare.heads]) ?_ (.inl rfl) (fun E => linear_square_holds_at (E := E))
  intro E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare, List.mem_singleton] at he
  subst e
  simp only [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting] at hc
  slope_values [squareLinearBase] at hc
  exact ⟨.of_forall fun _ => by slope_values [squareLinearBase],
    (((HasNonzeroDerivativeNear.var t).const_mul hc.2).const_add (env "b" * 2⁻¹)).congr fun x => by
      slope_values [squareLinearBase]⟩

private noncomputable def linearSquareSample : String → ℂ
  | "a" | "b" | "m" => 0
  | "p" => 1 / 4
  | _ => 1

/-- At `x = 1`, the two powers are defined away from the cuts, although
`m - 2p + 1 = 1/2` and `2p` is not an integer. -/
private theorem linear_square_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P linearSquareSample c) ∧
      DefinedWithPowers I P linearSquareSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P linearSquareSample (rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting.conditions[3]!) := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingLinearSquare, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewritingAbsoluteSquare, rubi01_02_01_02Version4_16Rule018LinearPowerTimesQuadraticPowerRewriting, squareLinearBase,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.getElem!_cons_succ,
    List.getElem!_cons_zero]
  read_rule
  norm_num [linearSquareSample, PowerExtension.complexWithHeads, Complex.slitPlane]

end OSR.Rubi
