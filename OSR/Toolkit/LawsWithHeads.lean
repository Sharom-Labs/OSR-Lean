module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.HeadSemantics

@[expose] public section
noncomputable section

/-! The laws of logarithms, powers, and inverse functions in an interpretation with heads. (Those of `PowerDerivativeLaws` are in `OSR/FractionalPower/WithExt.lean`.) -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem LogDerivativeLaws.real_with_heads (E : HeadInterpretation ℝ) : LogDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨LogDerivativeLaws.real.ln, LogDerivativeLaws.real.ln_ne, LogDerivativeLaws.real.nhds⟩

theorem PowerAlgebraLaws.real_with_heads (E : HeadInterpretation ℝ) :
    PowerAlgebraLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) :=
  ⟨PowerAlgebraLaws.real.add, PowerAlgebraLaws.real.mul_int, PowerAlgebraLaws.real.ne_zero, PowerAlgebraLaws.real.mul_base,
    PowerAlgebraLaws.real.const_base⟩

theorem PowerAlgebraLaws.complex_with_heads (E : HeadInterpretation ℂ) :
    PowerAlgebraLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) :=
  ⟨PowerAlgebraLaws.complex.add, PowerAlgebraLaws.complex.mul_int, PowerAlgebraLaws.complex.ne_zero,
    PowerAlgebraLaws.complex.mul_base, PowerAlgebraLaws.complex.const_base⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {t : 𝕜}

theorem inverseFunctionDerivativeLaws_realWithHeads (E : HeadInterpretation ℝ) : InverseFunctionDerivativeLaws (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨InverseFunctionDerivativeLaws.real.root_sq, InverseFunctionDerivativeLaws.real.root, InverseFunctionDerivativeLaws.real.root_nhds, InverseFunctionDerivativeLaws.real.arctanh_ne,
    InverseFunctionDerivativeLaws.real.arctanh, InverseFunctionDerivativeLaws.real.arctanh_nhds, InverseFunctionDerivativeLaws.real.arcsinh_root,
    InverseFunctionDerivativeLaws.real.arcsinh, InverseFunctionDerivativeLaws.real.arcsinh_nhds, InverseFunctionDerivativeLaws.real.arccos_iff,
    InverseFunctionDerivativeLaws.real.arcsin_root, InverseFunctionDerivativeLaws.real.arcsin, InverseFunctionDerivativeLaws.real.arccos, InverseFunctionDerivativeLaws.real.arcsin_nhds,
    InverseFunctionDerivativeLaws.real.arcsin_ne⟩

theorem inverseFunctionDerivativeLaws_complexWithHeads (E : HeadInterpretation ℂ) : InverseFunctionDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) :=
  ⟨InverseFunctionDerivativeLaws.complex.root_sq, InverseFunctionDerivativeLaws.complex.root, InverseFunctionDerivativeLaws.complex.root_nhds,
    InverseFunctionDerivativeLaws.complex.arctanh_ne, InverseFunctionDerivativeLaws.complex.arctanh, InverseFunctionDerivativeLaws.complex.arctanh_nhds,
    InverseFunctionDerivativeLaws.complex.arcsinh_root, InverseFunctionDerivativeLaws.complex.arcsinh, InverseFunctionDerivativeLaws.complex.arcsinh_nhds,
    InverseFunctionDerivativeLaws.complex.arccos_iff, InverseFunctionDerivativeLaws.complex.arcsin_root, InverseFunctionDerivativeLaws.complex.arcsin,
    InverseFunctionDerivativeLaws.complex.arccos, InverseFunctionDerivativeLaws.complex.arcsin_nhds, InverseFunctionDerivativeLaws.complex.arcsin_ne⟩

end

end OSR.Toolkit
