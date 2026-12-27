module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules022To042WithTwoPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionValues

@[expose] public section
noncomputable section

/-! # Algebraic integrals in the real tangent coordinate -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealAffineTanChart

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def inv (u : Expr) := Expr.pow u (.int (-1))
def angle := add (.var "e") (mul (.var "f") (.var "x"))
def coord := Expr.app1 .tan angle
def lin (a b : String) (y : Expr) := add (.var a) (mul (.var b) y)
def quadratic := add (.int 1) (.pow (.var "x") (.int 2))

def root (u : Expr) := Expr.app2 .root u (.int 2)

inductive ChartKind where
  | twoPowers | linearFactor | rootRatio | overRootTan | threeHalvesOverLinear | threeHalvesOverRoot

def integrand (kind : ChartKind) (y : Expr) :=
  let A := lin "a" "b" y
  let C := lin "c" "d" y
  match kind with
  | .twoPowers => mul (.pow A (.var "m")) (.pow C (.var "n"))
  | .linearFactor => mul (.pow A (.var "m")) C
  | .rootRatio => mul (root A) (inv (root C))
  | .overRootTan => mul C (inv (root (mul (.var "b") y)))
  | .threeHalvesOverLinear => mul (.pow A (mul (.int 3) (inv (.int 2)))) (inv C)
  | .threeHalvesOverRoot => mul (.pow A (mul (.int 3) (inv (.int 2)))) (inv (root C))

def chart (r : CalculusRule) (kind : ChartKind) : CalculusRule :=
  { r with
    shape := .antiderivSubst
    x := "x"
    body := integrand kind coord
    conditions := [.ne (.var "f") (.int 0)]
    result := mul (inv (.var "f")) (.var "I1")
    integrals := [("I1", mul (integrand kind (.var "x")) (inv quadratic))]
    substs := [("I1", coord)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real tangent substitution with the full positive quadratic denominator" }

end RealAffineTanChart

open RealAffineTanChart

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (kind : ChartKind) :
    (chart r kind).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r kind).body := by
  let L := InterpretationLaws.realWithHeads E
  cases kind <;>
    (refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
      (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t _ _ => ?_)
  all_goals
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
    simp only [chart, integrand, coord, angle, lin, quadratic, RealAffineTanChart.add, RealAffineTanChart.mul, RealAffineTanChart.inv, RealAffineTanChart.root]
    slope_values [chart] at hc ⊢
    simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, realWithHeads_pow,
      pow_defined_iff_real, Real.rpow_neg_one, Real.rpow_two, true_and, intValue_real_two, intValue_real_neg_one]
    refine ⟨(env "f")⁻¹, .of_forall fun x hx => ?_⟩
    let z := env "e" + env "f" * x
    have hQ : 0 < 1 + Real.tan z ^ 2 := by positivity
    have hC : Real.cos z ≠ 0 := by first | exact hx.1.1 | exact hx.1
    refine ⟨⟨hC, FunctionHasDerivativeAt.tan L.fn hC rfl⟩, ?_, hc, rfl, ?_, mul_ne_zero hQ.ne' hc⟩
    · first
      | exact ⟨⟨hx.1.2, hx.2.2⟩, hQ.ne'⟩
      | exact ⟨hx.1.2, hQ.ne'⟩
      | exact ⟨⟨hx.1.2, hx.2.1.2, hx.2.2⟩, hQ.ne'⟩
      | exact ⟨⟨hx.2.1.2, hx.2.2⟩, hQ.ne'⟩
    · dsimp only [z] at hQ
      field_simp [hc, hQ.ne']

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution .twoPowers with
    id := "integration.rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution .twoPowers

private theorem real_tan_chart_instance_2 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealAffineTanChart.add, RealAffineTanChart.mul, RealAffineTanChart.inv, RealAffineTanChart.root,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined, intValue_real_two, intValue_real_neg_one]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution .linearFactor with
    id := "integration.rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitution .linearFactor

private theorem real_tan_chart_instance_18 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_02_01Rule018PowerOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealAffineTanChart.add, RealAffineTanChart.mul, RealAffineTanChart.inv, RealAffineTanChart.root,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined, intValue_real_two, intValue_real_neg_one]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution .rootRatio with
    id := "integration.rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitution .rootRatio

private theorem real_tan_chart_instance_25 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_02_01Rule025SqrtOfLinearInTanOverSqrtOfLinearInTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealAffineTanChart.add, RealAffineTanChart.mul, RealAffineTanChart.inv, RealAffineTanChart.root,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined, intValue_real_two, intValue_real_neg_one]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution .twoPowers with
    id := "integration.rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitution .twoPowers

private theorem real_tan_chart_instance_45 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_02_01Rule045TwoPowersOfLinearInTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealAffineTanChart.add, RealAffineTanChart.mul, RealAffineTanChart.inv, RealAffineTanChart.root,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined, intValue_real_two, intValue_real_neg_one]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution .overRootTan with
    id := "integration.rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitution .overRootTan

private theorem real_tan_chart_instance_13 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then Real.pi / 4 - 1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_02_01Rule013LinearInTanOverSqrtTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealAffineTanChart.add, RealAffineTanChart.mul, RealAffineTanChart.inv, RealAffineTanChart.root,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined, intValue_real_two, intValue_real_neg_one,
    Real.tan_pi_div_four, Real.cos_pi_div_four]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion .threeHalvesOverLinear with
    id := "integration.rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian" }

def rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian_holds_real :
    rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansion .threeHalvesOverLinear

private theorem real_tan_chart_instance_35 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_02_01Rule035ThreeHalvesPowerOfLinearInTanOverLinearInTanExpansionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealAffineTanChart.add, RealAffineTanChart.mul, RealAffineTanChart.inv, RealAffineTanChart.root,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined, intValue_real_two, intValue_real_neg_one]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion .threeHalvesOverRoot with
    id := "integration.rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian" }

def rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian_holds_real :
    rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansion .threeHalvesOverRoot

private theorem real_tan_chart_instance_36 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_02_01Rule036ThreeHalvesPowerOfLinearInTanOverSqrtOfLinearInTanExpansionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealAffineTanChart.add, RealAffineTanChart.mul, RealAffineTanChart.inv, RealAffineTanChart.root,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined, intValue_real_two, intValue_real_neg_one]

end OSR.Rubi
