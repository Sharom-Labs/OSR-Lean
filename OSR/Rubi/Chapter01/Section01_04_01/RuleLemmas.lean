module

public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076

@[expose] public section
noncomputable section

/-! # Section 1.4.1, about the statements of its rules: where the result of rule 56 is defined

Lemmas that other sections can use go in `OSR/Toolkit`, stated without a rule. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

/-- A nonzero d is necessary for the printed source multiplier to be defined,
even if its outer exponent is zero. -/
theorem rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_result_defined_only_if (I : FieldInterpretation K) (env : String → K) (hd : env "d" = 0) :
    ¬Defined I env rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting.result := by
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  simp [rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting, Defined, eval, im, hd]

end

end OSR.Rubi
