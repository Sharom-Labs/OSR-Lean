module

public import OSR.Heads.Erfi
import OSR.Toolkit.SquareRootCalc

@[expose] public section

/-!
# Error functions, for both domains

Rubi's results with `Erf` and `Erfi` have the argument `√u / √c` or `(c + d x) √k`, and a factor
`√(π c)`.  `ErfDerivativeLaws` collects what their proofs use (`SquareRootLaws`, in `SquareRootCalc`, does so for
the roots), so that one proof serves ℝ and ℂ.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `I` reads `Erf` as `erf` and `Erfi` as `erfi`. -/
structure ErfDerivativeLaws (I : FieldInterpretation 𝕜) (erf erfi : 𝕜 → 𝕜) : Prop where
  erf_deriv : ∀ z, HasDerivAt erf (2 / I.root I.pi 2 * I.exp (-z ^ 2)) z
  erfi_deriv : ∀ z, HasDerivAt erfi (2 / I.root I.pi 2 * I.exp (z ^ 2)) z

theorem ErfDerivativeLaws.real (E : HeadInterpretation ℝ) :
    ErfDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) Heads.realErf Heads.realErfi :=
  ⟨Heads.hasDerivAt_realErf, Heads.hasDerivAt_realErfi⟩

theorem ErfDerivativeLaws.complex (E : HeadInterpretation ℂ) :
    ErfDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) Heads.complexErf Heads.complexErfi := by
  constructor <;> intro z <;> change HasDerivAt _ (2 / ComplexFunctions.sqrt (Real.pi : ℂ) * _) z <;>
    rw [complex_sqrt_pi]
  · exact Heads.hasDerivAt_complexErf z
  · exact Heads.hasDerivAt_complexErfi z

end OSR.Toolkit
