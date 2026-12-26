module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import OSR.Core.Calculus
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Section 4.1.6: a counterexample at the angle with cosine 3/5 and sine 4/5. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- `a = 5`, `b = 3`, `c = 4`, `d = 0`, `e = 1`. -/
def Section04_01_06.sampleWithPythagoreanTriple {𝕜 : Type} [NontriviallyNormedField 𝕜] (s : String) : 𝕜 :=
  if s = "a" then 5 else if s = "b" then 3 else if s = "c" then 4 else if s = "d" then 0 else 1

theorem Section04_01_06.real_cos_arccos_three_fifths : Real.cos (Real.arccos (3 / 5)) = 3 / 5 := Real.cos_arccos (by norm_num) (by norm_num)

theorem Section04_01_06.real_sin_arccos_three_fifths : Real.sin (Real.arccos (3 / 5)) = 4 / 5 := by
  rw [Real.sin_arccos, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

end

end OSR.Rubi
