module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.RootQuotient

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The actual ratio of the square roots of `k W` and `W` is locally constant wherever both exist and are nonzero. -/
theorem InterpretationLaws.hasDerivAt_scaled_root_div_root_eq_zero
    {I : FieldInterpretation ℂ} {P : PowerExtension I} (L : InterpretationLaws I P)
    {U W : ℂ → ℂ} {dw k t : ℂ} (hk : k ≠ 0) (hw : HasDerivAt W dw t)
    (hW : I.rootDefined (W t) 2) (w0 : W t ≠ 0) (hU : I.rootDefined (U t) 2)
    (fac : ∀ x, U x = k * W x) :
    HasDerivAt (fun x => I.root (U x) 2 * (I.root (W x) 2)⁻¹) 0 t := by
  have eu : U = fun x => k * W x := funext fac
  have u0 : U t ≠ 0 := fac t ▸ mul_ne_zero hk w0
  have hu := eu ▸ hw.const_mul k
  have ew := (L.hasDerivAt_root_comp hw hW w0).2
  have ev := (L.hasDerivAt_root_comp hu hU u0).2
  rw [eu] at ev
  obtain ⟨ρ, -, -, eρ⟩ := L.exists_eventually_root_const_mul_eq hk hw.continuousAt
    (ew.and (hw.continuousAt.eventually_ne w0)) ev
  refine (hasDerivAt_const t ρ).congr_of_eventuallyEq ?_
  filter_upwards [ew, hw.continuousAt.eventually_ne w0, eρ] with x hd hx hρ
  rw [fac, hρ, mul_assoc, mul_inv_cancel₀ (L.root_sq_eq_and_root_ne_zero ⟨hd, hx⟩).2.2.2, mul_one]

/-- If `W = V² U` near `t`, then `V √U / √W` has square one and is locally constant. -/
theorem InterpretationLaws.hasDerivAt_mul_root_div_root_of_eventually_sq_mul {I : FieldInterpretation ℂ}
    {P : PowerExtension I} (L : InterpretationLaws I P) {U V W : ℂ → ℂ} {du dw t : ℂ}
    (hu : HasDerivAt U du t) (hw : HasDerivAt W dw t) (hv : ContinuousAt V t)
    (hU : I.rootDefined (U t) 2) (hW : I.rootDefined (W t) 2) (w0 : W t ≠ 0)
    (fac : ∀ᶠ x in 𝓝 t, W x = V x ^ 2 * U x) :
    HasDerivAt (fun x => V x * I.root (U x) 2 * (I.root (W x) 2)⁻¹) 0 t := by
  have u0 : U t ≠ 0 := right_ne_zero_of_mul (fac.self_of_nhds ▸ w0)
  have dU := L.hasDerivAt_root_comp hu hU u0
  have dW := L.hasDerivAt_root_comp hw hW w0
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  have hC := (hv.mul dU.1.continuousAt).mul (dW.1.continuousAt.inv₀ wR)
  have hsq : ∀ᶠ x in 𝓝 t, (V x * I.root (U x) 2 * (I.root (W x) 2)⁻¹) ^ 2 = 1 := by
    filter_upwards [dU.2, dW.2, fac, hw.continuousAt.eventually_ne w0] with x u w e hx
    rw [mul_pow, mul_pow, inv_pow, L.root_sq _ u, L.root_sq _ w, ← e, mul_inv_cancel₀ hx]
  exact (hasDerivAt_const t _).congr_of_eventuallyEq (eventually_const_of_sq hC one_ne_zero hsq)

end OSR.Toolkit
