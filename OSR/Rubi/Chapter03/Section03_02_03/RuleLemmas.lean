module

public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules001To016
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.WeightedRecurrence

@[expose] public section
noncomputable section

/-! # Section 3.2.3, about the statements of its rules: the corrected form of rule 1 and its proportional factors

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus

def _root_.OSR.Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy : CalculusRule := {Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting with id := Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting.id ++ "NondegenerateCopy",conditions := [_root_.OSR.Rubi.Section03_02_03.conditionDeterminantIsZero,.int (variableExpression "p")] ++ [conditionDNonzeroOrPZero]}

end

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]
variable [CharZero K]

theorem linear_powers_product_eq_proportional_linear_power (I : FieldInterpretation K) (env : String → K) (z weight : K)
    (guards : ∀ g ∈ Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.conditions, g.Holds I env)
    (source : Defined I (assignmentWithUAndX env z weight) fTimesProductOfLinearPowersPAndQ) :
    Defined I (assignmentWithUAndX env z weight) fTimesProportionalLinearPowerPPlusQ ∧
    eval I (assignmentWithUAndX env z weight) fTimesProductOfLinearPowersPAndQ=eval I (assignmentWithUAndX env z weight) fTimesProportionalLinearPowerPPlusQ := by
  have det := guards Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.conditions[0] (by exact List.getElem_mem ..)
  have cond := guards Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy.conditions[2] (by exact List.getElem_mem ..)
  simp [Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewriting,Rubi.rubi03_02_03Rule001FunctionTimesPowerOfLogOfPowerOfTwoLinearPowersRewritingNondegenerateCopy,Condition.Holds,Defined,eval] at det cond
  have rel : (env "a"+env "b"*z)*env "d"=env "b"*(env "c"+env "d"*z) := by
    linear_combination -det
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  rcases hr : I.toInt? (env "p") with _|p
  · simp [Defined,eval,assignmentWithUAndX,hr] at source
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,assignmentWithUAndX,hq] at source
  have pe := (I.toInt?_eq _ _).1 hr
  have qe := (I.toInt?_eq _ _).1 hq
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by rw [pe,qe];simp)
  have safe : env "d"≠0 ∨ p=0 := cond.imp_right (fun h => by exact_mod_cast (pe.symm.trans h))
  simp [Defined,eval,assignmentWithUAndX,linearCPlusDTimesX,hr,hq] at source
  have facts := proportional_zpow_mul_zpow_eq _ _ _ _ (env "f") p q rel safe source.1 source.2
  simpa [Defined,eval,assignmentWithUAndX,linearCPlusDTimesX,hr,hq,hs,im,and_assoc] using facts

end

end OSR.Toolkit
