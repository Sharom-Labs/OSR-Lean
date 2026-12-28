module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules025To026
import Mathlib.Data.String.Basic
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # The real arctanh substitution at any quadratic order -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder : CalculusRule :=
  { rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitution with
    id := "integration.rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.7 Miscellaneous inverse hyperbolic tangent:69"
    conditions := [.ne (.var "b") (.int 0),
    .ne (.var "v2") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "a") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "v1") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.int 2)) (.var "a")) (.var "b")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v1")) (.var "v2")))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.pow (.var "v1") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "v0")) (.var "v2")))) (.pow (.var "b") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.int 4) (.pow (.var "v2") (.int 2))))) (.int 0)] }

def rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder.heads : List HeadSemantics := []

private theorem rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder_substitution (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder.conditions rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder.body rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder.result
      rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder.integrals rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder.substs := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  let C := CoshOfArctanhLaws.realWithHeads E
  let A := TrigAndExpLaws.realWithHeads E
  refine L.substitutionHolds_of_hasStrictDerivAt_ne_zero fun env hc => ⟨P.pow (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) (env "n") * (env "b")⁻¹,
    fun x => I.fn .arctanh (env "a" + env "b" * x), fun v => ?_, fun x hF => ?_⟩
  · simp [exprValue, I]
  replace hF := hF.self_of_nhds
  simp only [rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder, rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨hb, hv, e1, e2, e3⟩ := hc
  have hl : I.fnDefined .arctanh (env "a" + env "b" * x) := by tauto
  obtain ⟨s1, s2⟩ := C.sech_arctanh_sq A hl
  have h4 : (4 : ℝ) * env "v2" ≠ 0 := mul_ne_zero (by norm_num) hv
  have key : env "v0" + env "v1" * x + env "v2" * x ^ 2 = (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹) *
      (1 - (env "a" + env "b" * x) ^ 2) := by
    rw [mul_right_comm, eq_mul_inv_iff_mul_eq₀ h4]
    linear_combination -e1 - x * e2 - x ^ 2 * e3
  have hp : P.powDefined (env "v0" + env "v1" * x + env "v2" * x ^ 2) (env "n") := hF.2
  have q0 := L.pow.ne_zero _ _ hp
  rw [key] at q0
  have w0 := right_ne_zero_of_mul q0
  let S := I.fn .sech (I.fn .arctanh (env "a" + env "b" * x))
  let W := 1 - (env "a" + env "b" * x) ^ 2
  let K := (-1 * (env "v1" ^ 2 + -1 * (4 * env "v0" * env "v2")) * (4 * env "v2")⁻¹)
  have hs : 0 < S := one_div_pos.mpr (Real.cosh_pos _)
  have hw : 0 < W := by
    change S ^ 2 = W at s2
    rw [← s2]; exact sq_pos_of_pos hs
  have hAlt : P.powDefined (K * W) (env "n") := key ▸ hp
  have p1 : P.powDefined K (env "n") :=
    powDefined_of_mul_of_int_or_pos_real hAlt (.inr hw) (mul_comm K W)
  have p2 : P.powDefined S (2 * (env "n" + 1)) := .inl hs
  have p3 : S ^ (2 * (env "n" + 1)) = W ^ env "n" * W := by
    rw [Real.rpow_mul hs.le, Real.rpow_two, show S^2 = W from s2, Real.rpow_add hw, Real.rpow_one]
  have hMul : (K * W) ^ env "n" = K ^ env "n" * W ^ env "n" := by
    rcases p1 with hp | ⟨_, j, hj⟩
    · exact Real.mul_rpow hp.le hw.le
    · rw [hj, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, mul_zpow]
  refine ⟨(1 - (env "a" + env "b" * x) ^ 2)⁻¹ * env "b", by tauto, ?_, ?_, ?_, ?_, ?_⟩
  · -- the derivative
    exact (C.hasStrictDerivAt_arctanh hl).comp x (hasStrictDerivAt_affine _ _ x)
  · exact mul_ne_zero (inv_ne_zero w0) hb
  · tauto
  · simp only [key]
    let F := I.ext.fn "f" [I.fn .arctanh (env "a" + env "b" * x)]
    change F * (K * W) ^ env "n" = K ^ env "n" * (env "b")⁻¹ * (F * S ^ (2 * (env "n" + 1)) * (W⁻¹ * env "b"))
    have hId : K ^ env "n" * (env "b")⁻¹ * (W⁻¹ * env "b") * S ^ (2 * (env "n" + 1)) =
        (K * W) ^ env "n" := by
      rw [p3, hMul]; field_simp [hw.ne', hb]
    linear_combination -F * hId
  · tauto

theorem rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder.heads rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder.heads], fun E _ => rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder_substitution E⟩

/-- The quadratic `1-x²` at order `1/3` and the constant function `f=1`. -/
theorem rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder_instance_real :
    let R := rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder
    let env : String → ℝ := fun s => if s = "a" then 0 else if s = "v1" then 0
      else if s = "v2" then -1 else if s = "n" then 1/3 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) env c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (.realWithHeads E) (Function.update env "x" 0) R.body := by
  simp only [rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitutionAtAnyRealOrder, rubi07_03_07Rule025FunctionOfArctanhOfLinearTimesQuadraticPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num
  have h : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 rfl
  simp [h]

end

end OSR.Rubi
