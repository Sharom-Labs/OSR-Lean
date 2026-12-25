module

public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Section 1.2.1.1, about the statements of its rules: what a defined result of rule 1 implies

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Toolkit

section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR OSR.Calculus
variable {K : Type} [NontriviallyNormedField K]

theorem c_ne_zero_or_p_eq_zero_of_result_defined (I : FieldInterpretation K) (env : String → K)
    (hd : Defined I env Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting.result) : env "c" ≠ 0 ∨ env "p" = 0 := by
  by_cases hc : env "c"=0
  · right
    cases hp : I.toInt? (env "p") with
    | none => simp [Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting,Defined,eval,toInt_neg_one,hp] at hd
    | some j =>
      have v := (I.toInt?_eq _ _).1 hp
      by_cases hj : j=0
      · simpa [hj] using v
      · simp [Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting,Defined,eval,toInt_neg_one,hp,hc,zero_zpow _ hj] at hd
  · exact Or.inl hc

theorem _root_.OSR.Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) :
    Defined I env Rubi.rubi01_02_01_01Rule001QuadraticPowerRewriting.result → env "c" ≠ 0 ∨ env "p" = 0 := c_ne_zero_or_p_eq_zero_of_result_defined I env

end

end OSR.Toolkit
