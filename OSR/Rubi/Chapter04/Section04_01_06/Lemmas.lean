module

public import OSR.Toolkit.Sine
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 4.1.6: sample values, and slopes that are not zero -/

namespace OSR.Rubi.Section04_01_06

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

def sampleWithANegativeTwo (s : String) : ℝ :=
  if s="a" then -2 else if s="b" ∨ s="A" ∨ s="e" then 1 else 0

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def conditionCTimesUpperBEqualsBTimesUpperC : Condition := .eq (_root_.OSR.Toolkit.sumExpression (_root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.variableExpression "c") (_root_.OSR.Toolkit.variableExpression "B")) (_root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.productExpression (.int (-1)) (_root_.OSR.Toolkit.variableExpression "b")) (_root_.OSR.Toolkit.variableExpression "C"))) (.int 0)

def conditionBTimesUpperCIsZero : Condition := .eq (_root_.OSR.Toolkit.productExpression (_root_.OSR.Toolkit.variableExpression "b") (_root_.OSR.Toolkit.variableExpression "C")) (.int 0)

def conditionEIsNonzero : Condition := .ne (_root_.OSR.Toolkit.variableExpression "e") (.int 0)

end

end OSR.Rubi.Section04_01_06
