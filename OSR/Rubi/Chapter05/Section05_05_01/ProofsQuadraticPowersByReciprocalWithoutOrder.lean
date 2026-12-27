module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules001To036
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReciprocalQuadraticOrders
import OSR.Toolkit.ReciprocalSubstitution

/-! # Reciprocal substitution for quadratic powers without order tests. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Reciprocal substitution using a power of the positive square. -/
def rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian : CalculusRule :=
  let y := Expr.var "x"
  let yy := Expr.pow y (.int 2)
  let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
  let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos arg))) (.var "n")
  { rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution with
    id := "integration.rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian"
    conditions := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow q (.var "p")) w) (.pow yy (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 1))))) (.pow y (.app2 .mul (.int (-1)) (.var "m"))))] }

/-- No additional heads are used. -/
def rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.heads : List HeadSemantics := []

private theorem rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.conditions rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.body
      rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.result rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.integrals rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.substs := by
  intro I P
  have L : InterpretationLaws I P := .realWithHeads E
  refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian, rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution] at hc ⊢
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
  | exact hf.1
  | exact hf.2
  | tauto
  | (rw [hQ, eM]; ring)

theorem rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.heads rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.heads], fun E _ => rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian_holds_of_laws E⟩

/-- A positive constant term and a non-half-integral order are allowed. -/
theorem rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian_instance :
    let env : String → ℝ := fun k => if k = "x" then 2 else if k = "p" then 1 / 3 else if k = "b" then 0 else 1
    AllConditionsHold .real .real env rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.conditions ∧
      TermIsDefined .real .real env rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian.body := by
  norm_num [rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitutionSquareJacobian, rubi05_05_01Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsecSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

/-- Reciprocal substitution using a power of the positive square. -/
def rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian : CalculusRule :=
  let y := Expr.var "x"
  let yy := Expr.pow y (.int 2)
  let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
  let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin arg))) (.var "n")
  { rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution with
    id := "integration.rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian"
    conditions := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow q (.var "p")) w) (.pow yy (.app2 .mul (.int (-1)) (.app2 .add (.var "p") (.int 1))))) (.pow y (.app2 .mul (.int (-1)) (.var "m"))))] }

/-- No additional heads are used. -/
def rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.heads : List HeadSemantics := []

private theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian_holds_of_laws (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.conditions rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.body
      rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.result rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.integrals rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.substs := by
  intro I P
  have L : InterpretationLaws I P := .realWithHeads E
  refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_real fun env hc => ?_
  simp only [rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian, rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution] at hc ⊢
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
  | exact hf.1
  | exact hf.2
  | tauto
  | (rw [hQ, eM]; ring)

theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.heads rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.heads], fun E _ => rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian_holds_of_laws E⟩

/-- A positive constant term and a non-half-integral order are allowed. -/
theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian_instance :
    let env : String → ℝ := fun k => if k = "x" then 2 else if k = "p" then 1 / 3 else if k = "b" then 0 else 1
    AllConditionsHold .real .real env rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.conditions ∧
      TermIsDefined .real .real env rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian.body := by
  norm_num [rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionSquareJacobian, rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.real, PowerExtension.real, Function.update]

/-- Reciprocal substitution without splitting the complex power. -/
def rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic : CalculusRule :=
  let y := Expr.var "x"
  let yy := Expr.pow y (.int 2)
  let q := Expr.app2 .add (.var "e") (.app2 .mul (.var "d") yy)
  let arg := Expr.app2 .mul y (.pow (.var "c") (.int (-1)))
  let w := Expr.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin arg))) (.var "n")
  { rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution with
    id := "integration.rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic"
    conditions := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul q (.pow yy (.int (-1)))) (.var "p")) w) (.pow yy (.int (-1)))) (.pow y (.app2 .mul (.int (-1)) (.var "m"))))] }

/-- No additional heads are used. -/
def rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.heads : List HeadSemantics := []

private theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_holds_of_laws (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    SubstitutionHoldsForAllExponents I P "x" rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.conditions rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.body
      rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.result rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.integrals rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.substs := by
  intro I P
  have L : InterpretationLaws I P := .complexWithHeads E
  refine L.substitution_open_map_near nonzeroDerivativeMapsAreOpen_complex fun env hc => ?_
  simp only [rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic, rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution] at hc ⊢
  read_rule at hc ⊢
  refine ⟨fun v => v⁻¹, fun v => -(v ^ 2)⁻¹, fun _ => -1, fun _ => by ring, fun _ _ => by ring, fun t ht _ => ?_⟩
  obtain ⟨hXQ, ⟨u0, hf⟩, hV⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have y0 : t⁻¹ ≠ 0 := inv_ne_zero t0
  have hz : t⁻¹ * (env "c")⁻¹ = (env "c" * t)⁻¹ := by rw [mul_inv, mul_comm]
  have hU : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := hXQ.2
  obtain ⟨dQ, hQ⟩ := reciprocal_quadratic_unsplit t0 hU
  have dY : t⁻¹ ^ 2 ≠ 0 := pow_ne_zero _ y0
  have dX : P.powDefined t (env "m") := hXQ.1
  obtain ⟨dM, eM⟩ := PowersOfReciprocalsLaw.complexWithHeads E _ _ dX
  refine ⟨hasDerivAt_inv t0, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero 2 t0)), hasDerivAt_const _ _, ?_⟩
  simp only [hz, neg_one_mul]
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [hQ, eM]; rw [← inv_pow, inv_inv]; field_simp; ring)

theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.heads rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.heads], fun E _ => rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_holds_of_laws E⟩

/-- A positive constant term and a non-half-integral order are allowed. -/
theorem rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic_instance :
    let env : String → ℂ := fun k => if k = "x" then 2 else if k = "p" then 1 / 3 else if k = "b" then 0 else 1
    AllConditionsHold .complex .complex env rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.conditions ∧
      TermIsDefined .complex .complex env rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic.body := by
  norm_num [rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitutionUnsplitQuadratic, rubi05_05_01Rule030XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccscSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    Expr.closed, FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.slitPlane]

end OSR.Rubi
