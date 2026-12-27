module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionValues

@[expose] public section
noncomputable section

/-! # Algebraic integrals in the real tangent coordinate -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealThreeAffineTanChart

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def inv (u : Expr) := Expr.pow u (.int (-1))
def angle := add (.var "e") (mul (.var "f") (.var "x"))
def coord := Expr.app1 .tan angle
def lin (a b : String) (y : Expr) := add (.var a) (mul (.var b) y)
def quadratic := add (.int 1) (.pow (.var "x") (.int 2))

def integrand (y : Expr) :=
  mul (mul (.pow (lin "a" "b" y) (.var "m")) (.pow (lin "c" "d" y) (.var "n"))) (lin "A" "B" y)

def chart (r : CalculusRule)  : CalculusRule :=
  { r with
    shape := .antiderivSubst
    x := "x"
    body := integrand coord
    conditions := [.ne (.var "f") (.int 0)]
    result := mul (inv (.var "f")) (.var "I1")
    integrals := [("I1", mul (integrand (.var "x")) (inv quadratic))]
    substs := [("I1", coord)]
    excluded := [], offCutReal := [], offCutComplex := []
    description := "Real tangent substitution with the full positive quadratic denominator" }

end RealThreeAffineTanChart

open RealThreeAffineTanChart

private theorem chart_holds (E : HeadInterpretation ℝ) (r : CalculusRule)  :
    (chart r ).HoldsForIntegrandWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (chart r ).body := by
  let L := InterpretationLaws.realWithHeads E
  (refine L.substitution_holds_of_locally_constant_factor nonzeroDerivativeMapsAreOpen_real (zs := [])
    (fun _ _ _ h => ⟨h, rfl, by simp⟩) _ (by rfl) (by decide) fun env hc t _ _ => ?_)
  simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, forall_true_left]
  simp only [chart, integrand, coord, angle, lin, quadratic, RealThreeAffineTanChart.add, RealThreeAffineTanChart.mul, RealThreeAffineTanChart.inv]
  slope_values [chart] at hc ⊢
  simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, realWithHeads_pow,
    pow_defined_iff_real, Real.rpow_neg_one, Real.rpow_two, true_and]
  refine ⟨(env "f")⁻¹, .of_forall fun x hx => ?_⟩
  let z := env "e" + env "f" * x
  have hQ : 0 < 1 + Real.tan z ^ 2 := by positivity
  have hC : Real.cos z ≠ 0 := by exact hx.1.1.1
  refine ⟨⟨hC, FunctionHasDerivativeAt.tan L.fn hC rfl⟩, ?_, hc, rfl, ?_, mul_ne_zero hQ.ne' hc⟩
  · exact ⟨⟨hx.1.1.2, hx.1.2.2⟩, hQ.ne'⟩
  · dsimp only [z] at hQ
    field_simp [hc, hQ.ne']

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution with
    id := "integration.rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitution

private theorem real_tan_chart_instance_1 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_03_01Rule001TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealThreeAffineTanChart.add, RealThreeAffineTanChart.mul, RealThreeAffineTanChart.inv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution with
    id := "integration.rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitution

private theorem real_tan_chart_instance_12 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_03_01Rule012TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealThreeAffineTanChart.add, RealThreeAffineTanChart.mul, RealThreeAffineTanChart.inv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution with
    id := "integration.rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution

private theorem real_tan_chart_instance_16 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealThreeAffineTanChart.add, RealThreeAffineTanChart.mul, RealThreeAffineTanChart.inv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined]

/-- The new integral has no trigonometric functions and retains the full Jacobian of the tangent substitution. -/
def rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian : CalculusRule :=
  { chart rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution with
    id := "integration.rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian" }

def rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads : List HeadSemantics := []

theorem rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian_holds_real :
    rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.HoldsForAllExponentsWithHeads rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads .real := .of_off_all_cuts_real <| by
  refine ⟨by simp [rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact chart_holds E rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitution

private theorem real_tan_chart_instance_31 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian
    let s : String → ℝ := fun s => if s = "e" then -1 else if s = "d" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp [rubi04_03_03_01Rule031TwoPowersOfLinearInTanTimesLinearInTanSubstitutionRealQuadraticJacobian, chart, integrand, coord, angle, lin, RealThreeAffineTanChart.add, RealThreeAffineTanChart.mul, RealThreeAffineTanChart.inv,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, RealPowerIsDefined]

end OSR.Rubi
