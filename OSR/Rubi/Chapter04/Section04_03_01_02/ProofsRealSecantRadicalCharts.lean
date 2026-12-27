module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_01_02.StatedRules001To034AndVersion4_16Rules022To026
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionValues

@[expose] public section
noncomputable section

/-! # Real tangent charts for square-root and three-halves secant forms -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealSecantRadical

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def inv (u : Expr) := Expr.pow u (.int (-1))
def root (u : Expr) := Expr.app2 .root u (.int 2)
def threeHalves := mul (.int 3) (inv (.int 2))
def angle := add (.var "e") (mul (.var "f") (.var "x"))
def coord := Expr.app1 .tan angle
def linearRoot (u : Expr) := root (add (.var "a") (mul (.var "b") u))
def input (reciprocal cubic : Bool) :=
  let V := mul (.var "d") (.app1 (if reciprocal then .cos else .sec) angle)
  let scale := if cubic then .pow V threeHalves else root V
  mul (if reciprocal then inv scale else scale)
    (if cubic then inv (linearRoot coord) else linearRoot coord)

def chart (r : CalculusRule) (reciprocal cubic : Bool) : CalculusRule :=
  let S := .app1 .abs (.var "d")
  let A := if cubic then .pow S threeHalves else root S
  let Q := add (.int 1) (.pow (.var "x") (.int 2))
  let q := mul (.int (if cubic then -1 else -3)) (inv (.int 4))
  let U := linearRoot (.var "x")
  { r with
    shape := .antiderivSubst
    x := "x"
    body := input reciprocal cubic
    conditions := [.ne (.var "f") (.int 0)]
    result := mul (mul (if reciprocal then inv A else A) (inv (.var "f"))) (.var "I1")
    integrals := [("I1", mul (.pow Q q) (if cubic then inv U else U))]
    substs := [("I1", coord)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real tangent substitution leaving powers of a linear and a positive quadratic polynomial" }

end RealSecantRadical

open RealSecantRadical

private theorem positive_quadratic {z : ℝ} (hc : Real.cos z ≠ 0) :
    let Q := 1 + Real.tan z ^ 2
    0 < Q ∧ Q ^ ((1 : ℝ) / 2) = |RealFunctions.sec z| ∧ Q ^ (-(1 : ℝ) / 2) = |Real.cos z| := by
  intro Q
  have hQ : Q = ((Real.cos z)⁻¹) ^ 2 := by
    dsimp [Q]
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc]
    linarith [Real.sin_sq_add_cos_sq z]
  have hpos : 0 < Q := by rw [hQ]; positivity
  have hs : Q ^ ((1 : ℝ) / 2) = |RealFunctions.sec z| := by
    rw [← Real.sqrt_eq_rpow, hQ, Real.sqrt_sq_eq_abs, RealFunctions.sec, one_div]
  refine ⟨hpos, hs, ?_⟩
  rw [neg_div, Real.rpow_neg hpos.le, hs, RealFunctions.sec, one_div, abs_inv, inv_inv]

private theorem root_chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (reciprocal cubic : Bool) :
    (chart r reciprocal cubic).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r reciprocal cubic).body := by
  let L := InterpretationLaws.realWithHeads E
  have hthree : ∀ k : ℤ, (3 : ℝ) / 2 ≠ (k : ℝ) := by
    intro k h
    have h' := (intValue?_eq_some_iff _ _).2 h
    simp [intValue_real_three_halves_eq_none] at h'
  cases reciprocal <;> cases cubic <;>
    (refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
      (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t _ _ => ?_)
  all_goals
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
    simp only [chart, input, coord, angle, linearRoot, threeHalves, RealSecantRadical.add, RealSecantRadical.mul,
      RealSecantRadical.inv, RealSecantRadical.root, Bool.false_eq_true, ite_true, ite_false]
    slope_values [chart] at hc ⊢
    simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      realWithHeads_pow, pow_defined_iff_real, Real.rpow_neg_one, Real.rpow_two, intValue_real_two,
      true_and, ← div_eq_mul_inv, hthree,
      false_and, exists_false, false_or]
    generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
    have hf : f ≠ 0 := hc
  case' false.false => refine ⟨√|d| / f, .of_forall fun x hx => ?_⟩
  case' false.true => refine ⟨|d| ^ (3 / 2 : ℝ) / f, .of_forall fun x hx => ?_⟩
  case' true.false => refine ⟨(√|d|)⁻¹ / f, .of_forall fun x hx => ?_⟩
  case' true.true => refine ⟨(|d| ^ (3 / 2 : ℝ))⁻¹ / f, .of_forall fun x hx => ?_⟩
  all_goals
    let z := e + f * x
    let Q := 1 + Real.tan z ^ 2
    have hc0 : Real.cos z ≠ 0 := by
      first | exact hx.1.1 | exact hx.2.1 | exact hx.2.1.1
    have hu : 0 ≤ a + b * Real.tan z := by
      first | exact hx.2.2 | exact hx.2.1.2
    obtain ⟨hQ, hSec, hCos⟩ := positive_quadratic hc0
    have hAdd (k : ℝ) : Q ^ k * Q = Q ^ (k + 1) := by rw [Real.rpow_add hQ, Real.rpow_one]
    refine ⟨⟨hc0, FunctionHasDerivativeAt.tan L.fn hc0 rfl⟩, ?_, ?_, rfl, ?_, mul_ne_zero hQ.ne' hf⟩
    · first | exact ⟨Or.inr (Or.inl hQ), hu⟩ | exact ⟨Or.inr (Or.inl hQ), hu, hx.2.2⟩
    · first
      | exact ⟨abs_nonneg _, hf⟩
      | exact ⟨Or.inl (abs_pos.mpr (left_ne_zero_of_mul hx.1.2.ne_zero)), hf⟩
      | have hp := lt_of_le_of_ne hx.1.1 (fun e => hx.1.2 (by rw [← e, Real.sqrt_zero]))
        have hd : 0 < |d| := abs_pos.mpr (left_ne_zero_of_mul hp.ne')
        exact ⟨⟨hd.le, (Real.sqrt_pos.2 hd).ne'⟩, hf⟩
      | have hd : 0 < |d| := abs_pos.mpr (left_ne_zero_of_mul hx.1.1.ne_zero)
        exact ⟨⟨Or.inl hd, (Real.rpow_pos_of_pos hd _).ne'⟩, hf⟩
  case false.false =>
    have hBase : d * RealFunctions.sec z = |d| * Q ^ ((1 : ℝ) / 2) := by
      rw [hSec, ← abs_mul, abs_of_nonneg hx.1.2]
    rw [show d * RealFunctions.sec (e + f * x) = _ from hBase, Real.sqrt_mul (abs_nonneg _),
      Real.sqrt_eq_rpow (Q ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hQ.le]
    change √|d| / f * (Q ^ (-3 / 4 : ℝ) * √(a + b * Real.tan z) * (Q * f)) = _
    rw [show (1 / 2 : ℝ) * (1 / 2) = -3 / 4 + 1 by norm_num, ← hAdd]
    field_simp [hf]
    ring
  case false.true =>
    have hp : 0 < d * RealFunctions.sec z := hx.1.2.pos (by simpa using hthree)
    have hBase : d * RealFunctions.sec z = |d| * Q ^ ((1 : ℝ) / 2) := by
      rw [hSec, ← abs_mul, abs_of_pos hp]
    rw [show d * RealFunctions.sec (e + f * x) = _ from hBase,
      Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le]
    change |d| ^ (3 / 2 : ℝ) / f * (Q ^ (-1 / 4 : ℝ) / √(a + b * Real.tan z) * (Q * f)) = _
    rw [show (1 / 2 : ℝ) * (3 / 2) = -1 / 4 + 1 by norm_num, ← hAdd]
    dsimp only [z]
    field_simp [hf, hx.2.2]
  case true.false =>
    have hp := lt_of_le_of_ne hx.1.1 (fun e => hx.1.2 (by rw [← e, Real.sqrt_zero]))
    have hBase : d * Real.cos z = |d| * Q ^ (-(1 : ℝ) / 2) := by
      rw [hCos, ← abs_mul, abs_of_pos hp]
    rw [show d * Real.cos (e + f * x) = _ from hBase, Real.sqrt_mul (abs_nonneg _),
      Real.sqrt_eq_rpow (Q ^ (-(1 : ℝ) / 2)), ← Real.rpow_mul hQ.le, mul_inv]
    rw [show (-(1 : ℝ) / 2) * (1 / 2) = -((-3 / 4 : ℝ) + 1) by norm_num,
      Real.rpow_neg hQ.le, inv_inv, ← hAdd]
    change (√|d|)⁻¹ / f * (Q ^ (-3 / 4 : ℝ) * √(a + b * Real.tan z) * (Q * f)) = _
    field_simp [hf]
    ring
  case true.true =>
    have hp : 0 < d * Real.cos z := hx.1.1.pos (by simpa using hthree)
    have hBase : d * Real.cos z = |d| * Q ^ (-(1 : ℝ) / 2) := by
      rw [hCos, ← abs_mul, abs_of_pos hp]
    rw [show d * Real.cos (e + f * x) = _ from hBase,
      Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hQ.le _), ← Real.rpow_mul hQ.le, mul_inv]
    rw [show (-(1 : ℝ) / 2) * (3 / 2) = -((-1 / 4 : ℝ) + 1) by norm_num,
      Real.rpow_neg hQ.le, inv_inv, ← hAdd]
    change (|d| ^ (3 / 2 : ℝ))⁻¹ / f * (Q ^ (-1 / 4 : ℝ) / √(a + b * Real.tan z) * (Q * f)) = _
    dsimp only [z]
    field_simp [hf, hx.2.2]

/-- An algebraic integral in the tangent coordinate, with no real branch cut. -/
def rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart : CalculusRule :=
  { chart rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitution false false with
    id := "integration.rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart" }

def rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart_holds_real :
    rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact root_chart_holds E rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitution false false

private theorem secant_radical_instance_10 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart
    let s : String → ℝ := fun s => if s = "e" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule010SqrtSecTimesSqrtOfLinearInTanSubstitutionRealRadicalChart]
  simp [chart, input, coord, angle, linearRoot, threeHalves, RealSecantRadical.add, RealSecantRadical.mul,
    RealSecantRadical.inv, RealSecantRadical.root, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, intValue_real_two, intValue_real_neg_one, RealFunctions.sec, RealPowerIsDefined]

/-- An algebraic integral in the tangent coordinate, with no real branch cut. -/
def rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart : CalculusRule :=
  { chart rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewriting false true with
    id := "integration.rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart" }

def rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart_holds_real :
    rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact root_chart_holds E rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewriting false true

private theorem secant_radical_instance_14 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart
    let s : String → ℝ := fun s => if s = "e" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule014SecToThreeHalvesOverSqrtOfLinearInTanRewritingRealRadicalChart]
  simp [chart, input, coord, angle, linearRoot, threeHalves, RealSecantRadical.add, RealSecantRadical.mul,
    RealSecantRadical.inv, RealSecantRadical.root, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, intValue_real_two, intValue_real_neg_one, RealFunctions.sec, RealPowerIsDefined]

/-- An algebraic integral in the tangent coordinate, with no real branch cut. -/
def rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart : CalculusRule :=
  { chart rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitution true false with
    id := "integration.rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart" }

def rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart_holds_real :
    rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact root_chart_holds E rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitution true false

private theorem secant_radical_instance_32 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart
    let s : String → ℝ := fun s => if s = "e" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule032SqrtOfLinearInTanOverSqrtCosSubstitutionRealRadicalChart]
  simp [chart, input, coord, angle, linearRoot, threeHalves, RealSecantRadical.add, RealSecantRadical.mul,
    RealSecantRadical.inv, RealSecantRadical.root, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, intValue_real_two, intValue_real_neg_one, RealFunctions.sec, RealPowerIsDefined]

/-- An algebraic integral in the tangent coordinate, with no real branch cut. -/
def rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart : CalculusRule :=
  { chart rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewriting true true with
    id := "integration.rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart" }

def rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart.heads : List HeadSemantics := []

theorem rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart_holds_real :
    rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart.HoldsForAllExponentsWithHeads rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart.heads .real := by
  refine ⟨by simp [rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact root_chart_holds E rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewriting true true

private theorem secant_radical_instance_33 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart
    let s : String → ℝ := fun s => if s = "e" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_02Rule033OneOverProductOfCosToThreeHalvesAndSqrtOfLinearInTanRewritingRealRadicalChart]
  simp [chart, input, coord, angle, linearRoot, threeHalves, RealSecantRadical.add, RealSecantRadical.mul,
    RealSecantRadical.inv, RealSecantRadical.root, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, pow_defined_iff_real,
    realWithHeads_pow, intValue_real_two, intValue_real_neg_one, RealFunctions.sec, RealPowerIsDefined]

end OSR.Rubi
