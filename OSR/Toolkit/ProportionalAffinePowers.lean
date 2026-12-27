module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.PowerWeight

@[expose] public section

/-! # Move a power across two proportional affine bases without switching branches -/

namespace OSR.Toolkit.ProportionalAffinePowers
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

def CanMerge {𝕜 : Type} [RCLike 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ u m n : 𝕜, P.powDefined u m → ((¬∃ j : ℤ, m = j) ∨ (∃ j : ℤ, n = j)) →
    P.powDefined u n ∧ P.powDefined u (m+n) ∧ P.pow u (m+n) = P.pow u m * P.pow u n

theorem merge_real : CanMerge .real .real := by
  intro u m n hm H
  have hn : PowerExtension.real.powDefined u n := by
    rcases H with h | ⟨j, rfl⟩
    · exact .inl (hm.resolve_right (fun hj => h hj.2))
    · exact InterpretationLaws.real.pow.int_defined _ _ (InterpretationLaws.real.pow.ne_zero _ _ hm)
  exact ⟨hn, rpow_add_of_defined hm hn⟩

theorem merge_complex : CanMerge .complex .complex := by
  intro u m n hm H
  have h0 := InterpretationLaws.complex.pow.ne_zero _ _ hm
  have hn : PowerExtension.complex.powDefined u n := by
    rcases H with h | ⟨j, rfl⟩
    · exact .inl (hm.resolve_right (fun hj => h hj.2))
    · exact InterpretationLaws.complex.pow.int_defined _ _ h0
  refine ⟨hn, ?_, Complex.cpow_add _ _ h0⟩
  rcases hm with h | ⟨-, j, rfl⟩
  · exact .inl h
  rcases hn with h | ⟨-, k, rfl⟩
  · exact .inl h
  exact .inr ⟨h0, j+k, by push_cast; rfl⟩

private theorem factor_eventually_eq {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) {d e f g n t : 𝕜} (hdet : e*f = d*g)
    (h : ∀ᶠ x in 𝓝 t, P.powDefined (d + e*x) n ∧ P.powDefined (f + g*x) n) :
    ∀ᶠ x in 𝓝 t, P.pow (f + g*x) n * (P.pow (d + e*x) n)⁻¹ =
      P.pow (f + g*t) n * (P.pow (d + e*t) n)⁻¹ := by
  refine eventually_const_of_hasDerivAt_zero (κ := fun x => P.pow (f + g*x) n * (P.pow (d + e*x) n)⁻¹) ?_
  filter_upwards [h] with x hx
  have hu : HasStrictDerivAt (fun y => d + e*y) e x := by
    simpa using ((hasStrictDerivAt_id x).const_mul e).const_add d
  have hv : HasStrictDerivAt (fun y => f + g*y) g x := by
    simpa using ((hasStrictDerivAt_id x).const_mul g).const_add f
  have hu' := (hasStrictDerivAt_powerExtension_comp L.pow hu hx.1).hasDerivAt
  have hv' := (hasStrictDerivAt_powerExtension_comp L.pow hv hx.2).hasDerivAt
  have hU := L.pow.ne_zero _ _ hx.1
  have hV := L.pow.ne_zero _ _ hx.2
  have hP := L.alg.ne_zero _ _ hx.1
  refine (hv'.fun_mul (hu'.fun_inv hP)).congr_deriv ?_
  have hlin : e*(f + g*x) = g*(d + e*x) := by linear_combination hdet
  generalize P.pow (d + e*x) n = A at hP ⊢
  generalize P.pow (f + g*x) n = B
  generalize d + e*x = a at hlin hU ⊢
  generalize f + g*x = b at hlin hV ⊢
  field_simp
  linear_combination -(n * B) * hlin

theorem merge_factor {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (M : CanMerge I P) {d e f g m n t : 𝕜}
    (hdet : e*f = d*g) (hchoice : (¬∃ j : ℤ, m = j) ∨ (∃ j : ℤ, n = j))
    (hu : P.powDefined (d + e*t) m) (hv : P.powDefined (f + g*t) n) :
    ∃ K, ∀ᶠ x in 𝓝 t, ∀ q : 𝕜, P.powDefined (d + e*x) m → P.powDefined (f + g*x) n →
      P.powDefined (d + e*x) (m+n) ∧ P.powDefined (d + e*x) n ∧ P.pow (d + e*x) n ≠ 0 ∧
      P.pow (f + g*x) n * (P.pow (d + e*x) n)⁻¹ = K ∧
      K * (P.pow (d + e*x) (m+n) * q) = P.pow (d + e*x) m * P.pow (f + g*x) n * q := by
  have hA : Continuous fun x : 𝕜 => d + e*x := by fun_prop
  have hB : Continuous fun x : 𝕜 => f + g*x := by fun_prop
  have hAu := hA.continuousAt.eventually (L.pow.defined_nhds _ _ (M _ _ _ hu hchoice).1)
  have hBv := hB.continuousAt.eventually (L.pow.defined_nhds _ _ hv)
  refine ⟨P.pow (f + g*t) n * (P.pow (d + e*t) n)⁻¹, (factor_eventually_eq L hdet (hAu.and hBv)).mono fun x hx q hx₁ _ => ?_⟩
  obtain ⟨hd, hm, he⟩ := M _ _ _ hx₁ hchoice
  have hn := L.alg.ne_zero _ _ hd
  refine ⟨hm, hd, hn, hx, ?_⟩
  rw [← hx, he]
  generalize P.pow (d + e*x) n = N at hn ⊢
  field_simp

end OSR.Toolkit.ProportionalAffinePowers
