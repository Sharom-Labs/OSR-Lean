module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReciprocalQuadraticOrders
import OSR.Toolkit.ReciprocalSubstitution

/-! # Reciprocal substitution for quadratic powers without order tests. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Reciprocal substitution using a power of the positive square. -/
def rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian : CalculusRule :=
  let y := Expr.var "x"
  let yy := Expr.pow y (.int 2)
  let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
  let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh arg))) (.var "n")
  { rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution with
    id := "integration.rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian"
    conditions := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow q (.var "p")) w) (.pow yy (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 1)))))] }

/-- No additional heads are used. -/
def rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.heads : List HeadSemantics := []

private theorem rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.conditions rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.body
      rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.result rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.integrals rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.substs := by
  intro I P
  have L : InterpretationLaws I P := .realWithHeads E
  refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian, rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun _ => -1, fun _ => by ring, fun _ _ => by ring, fun t ht _ => ?_⟩
  obtain ⟨hXQ, ⟨u0, hf⟩, hV⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have y0 : t⁻¹ ≠ 0 := inv_ne_zero t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := hXQ
  obtain ⟨dQ, dW, hQ⟩ := reciprocal_quadratic_orders_real E t0 hU
  refine ⟨hasDerivAt_inv t0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  simp only [hz, neg_one_mul]
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [hQ]; ring)

theorem rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.heads rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.heads], fun E _ => rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian_holds_of_laws E⟩

/-- A positive constant term and a non-half-integral order are allowed. -/
theorem rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian_instance :
    let env : String → ℝ := fun k => if k = "x" then 1 / 2 else if k = "p" then 1 / 3 else if k = "b" then 0 else 1
    AllConditionsHold .real .real env rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.conditions ∧
      TermIsDefined .real .real env rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.body := by
  norm_num [rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian, rubi07_05_01Rule019QuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

/-- Reciprocal substitution using a power of the positive square. -/
def rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian : CalculusRule :=
  let y := Expr.var "x"
  let yy := Expr.pow y (.int 2)
  let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
  let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh arg))) (.var "n")
  { rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution with
    id := "integration.rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian"
    conditions := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow q (.var "p")) w) (.pow yy (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 1)))))] }

/-- No additional heads are used. -/
def rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.heads : List HeadSemantics := []

private theorem rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.conditions rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.body
      rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.result rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.integrals rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.substs := by
  intro I P
  have L : InterpretationLaws I P := .realWithHeads E
  refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian, rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun _ => -1, fun _ => by ring, fun _ _ => by ring, fun t ht _ => ?_⟩
  obtain ⟨hXQ, ⟨u0, hf⟩, hV⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have y0 : t⁻¹ ≠ 0 := inv_ne_zero t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := hXQ
  obtain ⟨dQ, dW, hQ⟩ := reciprocal_quadratic_orders_real E t0 hU
  refine ⟨hasDerivAt_inv t0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  simp only [hz, neg_one_mul]
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [hQ]; ring)

theorem rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.heads rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.heads], fun E _ => rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian_holds_of_laws E⟩

/-- A positive constant term and a non-half-integral order are allowed. -/
theorem rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian_instance :
    let env : String → ℝ := fun k => if k = "x" then 2 else if k = "p" then 1 / 3 else if k = "b" then 0 else 1
    AllConditionsHold .real .real env rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.conditions ∧
      TermIsDefined .real .real env rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.body := by
  norm_num [rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian, rubi07_05_01Rule020QuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

/-- Reciprocal substitution using a power of the positive square. -/
def rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian : CalculusRule :=
  let y := Expr.var "x"
  let yy := Expr.pow y (.int 2)
  let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
  let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh arg))) (.var "n")
  { rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution with
    id := "integration.rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian"
    conditions := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow q (.var "p")) w) (.pow yy (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 1))))) (.pow y (.app2 .mul (.int (-1)) (.var "m"))))] }

/-- No additional heads are used. -/
def rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.heads : List HeadSemantics := []

private theorem rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.conditions rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.body
      rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.result rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.integrals rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.substs := by
  intro I P
  have L : InterpretationLaws I P := .realWithHeads E
  refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian, rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun _ => -1, fun _ => by ring, fun _ _ => by ring, fun t ht _ => ?_⟩
  obtain ⟨hXQ, ⟨u0, hf⟩, hV⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have y0 : t⁻¹ ≠ 0 := inv_ne_zero t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := hXQ.2
  obtain ⟨dQ, dW, hQ⟩ := reciprocal_quadratic_orders_real E t0 hU
  have dX : P.powDefined t (env "m") := hXQ.1
  obtain ⟨dM, eM⟩ := PowersOfReciprocalsLaw.realWithHeads E _ _ dX
  refine ⟨hasDerivAt_inv t0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  simp only [hz, neg_one_mul]
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [hQ, eM]; ring)

theorem rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.heads rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.heads], fun E _ => rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian_holds_of_laws E⟩

/-- A positive constant term and a non-half-integral order are allowed. -/
theorem rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian_instance :
    let env : String → ℝ := fun k => if k = "x" then 1 / 2 else if k = "p" then 1 / 3 else if k = "b" then 0 else 1
    AllConditionsHold .real .real env rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.conditions ∧
      TermIsDefined .real .real env rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian.body := by
  norm_num [rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitutionSquareJacobian, rubi07_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsechSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

/-- Reciprocal substitution using a power of the positive square. -/
def rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian : CalculusRule :=
  let y := Expr.var "x"
  let yy := Expr.pow y (.int 2)
  let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
  let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh arg))) (.var "n")
  { rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution with
    id := "integration.rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian"
    conditions := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow q (.var "p")) w) (.pow yy (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 1))))) (.pow y (.app2 .mul (.int (-1)) (.var "m"))))] }

/-- No additional heads are used. -/
def rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.heads : List HeadSemantics := []

private theorem rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P "x" rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.conditions rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.body
      rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.result rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.integrals rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.substs := by
  intro I P
  have L : InterpretationLaws I P := .realWithHeads E
  refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian, rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun _ => -1, fun _ => by ring, fun _ _ => by ring, fun t ht _ => ?_⟩
  obtain ⟨hXQ, ⟨u0, hf⟩, hV⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have y0 : t⁻¹ ≠ 0 := inv_ne_zero t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := hXQ.2
  obtain ⟨dQ, dW, hQ⟩ := reciprocal_quadratic_orders_real E t0 hU
  have dX : P.powDefined t (env "m") := hXQ.1
  obtain ⟨dM, eM⟩ := PowersOfReciprocalsLaw.realWithHeads E _ _ dX
  refine ⟨hasDerivAt_inv t0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  simp only [hz, neg_one_mul]
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [hQ, eM]; ring)

theorem rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.heads rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.heads], fun E _ => rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian_holds_of_laws E⟩

/-- A positive constant term and a non-half-integral order are allowed. -/
theorem rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian_instance :
    let env : String → ℝ := fun k => if k = "x" then 2 else if k = "p" then 1 / 3 else if k = "b" then 0 else 1
    AllConditionsHold .real .real env rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.conditions ∧
      TermIsDefined .real .real env rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian.body := by
  norm_num [rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitutionSquareJacobian, rubi07_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccschSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

end OSR.Rubi
