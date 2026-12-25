module

public import OSR.Rubi.Chapter03.Section03_03.StatedRule061
import OSR.Rubi.Chapter03.Section03_03.ProofsRule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting
import OSR.Toolkit.LogarithmFactor

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: the factor in the logarithm of `rule61` does not change with `x` -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The factor in the integral that remains does not change near a point off the cut. -/
theorem rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_power_factor_eventually_const (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ) (h0 : env "d" ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.body)
    (hC : ∀ e ∈ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting.offCutComplex, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" t) e ∈ Complex.slitPlane) :
    ∀ᶠ s in 𝓝 t, (env "d" * (env "e" + env "f" * s) ^ env "m") ^ env "n" *
        (env "d" ^ env "n" * (env "e" + env "f" * s) ^ (env "m" * env "n"))⁻¹ =
      (env "d" * (env "e" + env "f" * t) ^ env "m") ^ env "n" *
        (env "d" ^ env "n" * (env "e" + env "f" * t) ^ (env "m" * env "n"))⁻¹ := by
  have hC := hC _ List.mem_cons_self
  simp only [evalWithPowers] at hC
  have hp := h.mono fun v hv => rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewriting_powers_defined_of_integrand_defined _ _ _ hv
  simp only [String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    PowerExtension.complexWithHeads] at hp hC
  by_cases hn : ∃ k : ℤ, env "n" = k
  · obtain ⟨k, hk⟩ := hn
    have one : ∀ᶠ s in 𝓝 t, (env "d" * (env "e" + env "f" * s) ^ env "m") ^ env "n" *
        (env "d" ^ env "n" * (env "e" + env "f" * s) ^ (env "m" * env "n"))⁻¹ = 1 := hp.mono fun s hs => by
      have a : env "e" + env "f" * s ≠ 0 := hs.1.elim Complex.slitPlane_ne_zero (·.1)
      have b : (env "e" + env "f" * s) ^ env "m" ≠ 0 := by simp [Complex.cpow_eq_zero_iff, a]
      rw [hk, Complex.cpow_intCast, Complex.cpow_intCast, mul_comm (env "m"), Complex.cpow_int_mul, mul_zpow]
      exact mul_inv_cancel₀ (mul_ne_zero (zpow_ne_zero k h0) (zpow_ne_zero k b))
    exact one.mono fun s hs => hs.trans one.self_of_nhds.symm
  · exact power_factor_eventually_const (z := fun s => env "e" + env "f" * s) _ _ h0 (by fun_prop) hC
      (hp.self_of_nhds.2.resolve_right fun h => hn h.2)
end OSR.Rubi
