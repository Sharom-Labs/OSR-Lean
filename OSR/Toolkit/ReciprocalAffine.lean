module

public import OSR.Toolkit.EqualValues

@[expose] public section
noncomputable section

/-! # Rewriting with the reciprocal of a linear expression. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)

abbrev cOverAPlusBTimesExpression (X : Expr) := _root_.OSR.Toolkit.reciprocalExpression (productExpression (.var "c") (_root_.OSR.Toolkit.reciprocalExpression (sumExpression (.var "a") (productExpression (.var "b") X))))

abbrev aOverCPlusBTimesExpressionOverC (X : Expr) := sumExpression (productExpression (.var "a") (_root_.OSR.Toolkit.reciprocalExpression (.var "c"))) (productExpression (productExpression (.var "b") X) (_root_.OSR.Toolkit.reciprocalExpression (.var "c")))

theorem equalValuesWhereDefined_reciprocal_affine (X : Expr) : EqualValuesWhereDefined I E (_root_.OSR.Toolkit.cOverAPlusBTimesExpression X) (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC X) := by
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  intro source
  simp [Defined, eval, neg] at source ⊢
  exact ⟨⟨source.2.1,source.1.1,source.2.1⟩,by ring⟩

/-- Both transformations lift to an arbitrary expression in x as a common weight. -/
theorem equalValuesWhereDefined_mul_exp_reciprocal_affine (U : Expr) (op : UnaryOperation) : EqualValuesWhereDefined I E
    (productExpression U (.app1 .exp (productExpression (.var "n") (.app1 op (_root_.OSR.Toolkit.cOverAPlusBTimesExpression _root_.OSR.Toolkit.variableX)))))
    (productExpression U (.app1 .exp (productExpression (.var "n") (.app1 op (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC _root_.OSR.Toolkit.variableX))))) :=
  equalValuesWhereDefined_productExpression I E _ (equalValuesWhereDefined_unary_operation I E _ (equalValuesWhereDefined_productExpression I E _ (equalValuesWhereDefined_unary_operation I E _ (equalValuesWhereDefined_reciprocal_affine I E _))))

theorem equalValuesWhereDefined_mul_power_reciprocal_affine (U : Expr) (op : UnaryOperation) : EqualValuesWhereDefined I E
    (productExpression U (powerExpression (.app1 op (_root_.OSR.Toolkit.cOverAPlusBTimesExpression _root_.OSR.Toolkit.xPowerN)) (.var "m")))
    (productExpression U (powerExpression (.app1 op (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC _root_.OSR.Toolkit.xPowerN)) (.var "m"))) :=
  equalValuesWhereDefined_productExpression I E _ (equalValuesWhereDefined_powerExpression I E _ (equalValuesWhereDefined_unary_operation I E _ (equalValuesWhereDefined_reciprocal_affine I E _)))

theorem mul_exp_reciprocal_affine_holds (op : UnaryOperation) (U : Expr) :
    ReductionHolds I "x" [] (productExpression U (.app1 .exp (productExpression (.var "n") (.app1 op (_root_.OSR.Toolkit.cOverAPlusBTimesExpression _root_.OSR.Toolkit.variableX)))))
      (.var "I1") [("I1",productExpression U (.app1 .exp (productExpression (.var "n") (.app1 op (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC _root_.OSR.Toolkit.variableX)))))] :=
  rewriting_holds_of_equal_values I fun _ _ _ => equalValuesWhereDefined_mul_exp_reciprocal_affine I _ U op

theorem mul_power_reciprocal_affine_holds (op : UnaryOperation) (U : Expr) :
    ReductionHolds I "x" [] (productExpression U (powerExpression (.app1 op (_root_.OSR.Toolkit.cOverAPlusBTimesExpression _root_.OSR.Toolkit.xPowerN)) (.var "m")))
      (.var "I1") [("I1",productExpression U (powerExpression (.app1 op (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC _root_.OSR.Toolkit.xPowerN)) (.var "m")))] :=
  rewriting_holds_of_equal_values I fun _ _ _ => equalValuesWhereDefined_mul_power_reciprocal_affine I _ U op

end

end OSR.Toolkit
