module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.Toolkit

@[expose] public section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A shift by an integer preserves the power domain. For inverse sine, local
    definedness also supplies the nonzero square root used by its derivative. -/
theorem inverse_sine_power_shift_data (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) {a b c n t : 𝕜}
    (op : UnaryOperation) (hD : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (c * v))
    (hP : ∀ᶠ v in 𝓝 t, P.powDefined (a + b * I.fn op (c * v)) n) (j : ℤ) :
    (∀ᶠ v in 𝓝 t, I.rootDefined (1 + -(c ^ 2 * v ^ 2)) 2) ∧
    (∀ᶠ v in 𝓝 t, I.root (1 + -(c ^ 2 * v ^ 2)) 2 ≠ 0) ∧
    (∀ᶠ v in 𝓝 t, P.powDefined (a + b * I.fn op (c * v)) (n + (j : 𝕜))) := by
  obtain ⟨hd, hn⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul hD
    (r := fun v => 1 + -(c ^ 2 * v ^ 2)) (fun v => by ring)
  exact ⟨hd, hn, hP.mono fun _ hp => K.defined_of_eq_add_int j hp rfl⟩

end OSR.Toolkit
