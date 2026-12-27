module

public import OSR.Toolkit.InverseTangentValues

@[expose] public section

/-! # Recover the original coordinate and Jacobian in an arctangent substitution -/

namespace OSR.Toolkit.ArctangentCoordinate
open OSR OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem reciprocal (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I) {a t : 𝕜}
    (h0 : a * t ≠ 0) (hA : I.arctanDefined (a * t)⁻¹) :
    let y := I.arctan (a * t)⁻¹
    let D := (1 + ((a * t)⁻¹) ^ 2)⁻¹ * (-a / (a * t) ^ 2)
    HasDerivAt (fun v => I.arctan (a * v)⁻¹) D t ∧ D ≠ 0 ∧
    I.fnDefined .cot y ∧ I.fn .cot y = a * t ∧ (-1 * a⁻¹) * (1 + (a * t)^2) * D = 1 := by
  dsimp only
  have ha := left_ne_zero_of_mul h0
  have h1 : HasDerivAt (fun v => a * v) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have h2 := (V.arctan _ hA).comp t (h1.fun_inv h0)
  have hR := L.root_ne_zero (V.root _ hA) (V.ne _ hA)
  refine ⟨h2, mul_ne_zero (inv_ne_zero (V.ne _ hA)) (div_ne_zero (neg_ne_zero.2 ha) (pow_ne_zero 2 h0)),
    L.fn.cot_of _ (by rw [V.sin _ hA]; exact mul_ne_zero (inv_ne_zero h0) (inv_ne_zero hR)), ?_, ?_⟩
  · rw [L.fn.cot_eq, V.sin _ hA, V.cos _ hA]
    generalize I.root (1 + (a * t)⁻¹ ^ 2) 2 = r at hR ⊢
    generalize a * t = w at h0 ⊢
    field_simp
  · have hn := V.ne _ hA
    generalize a * t = w at hn h0 ⊢
    have h : (1 + w⁻¹ ^ 2) * w^2 = 1 + w^2 := by field_simp; ring
    rw [← h]
    generalize 1 + w⁻¹ ^ 2 = u at hn ⊢
    field_simp

theorem direct (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I) {a t : 𝕜}
    (h0 : a ≠ 0) (hA : I.arctanDefined (a * t)) :
    let y := I.arctan (a * t)
    let D := (1 + (a * t)^2)⁻¹ * a
    HasDerivAt (fun v => I.arctan (a * v)) D t ∧ D ≠ 0 ∧
    I.tanDefined y ∧ I.tan y = a * t ∧ a⁻¹ * (1 + (a * t)^2) * D = 1 := by
  dsimp only
  have h1 : HasDerivAt (fun v => a * v) a t := by simpa using (hasDerivAt_id' t).const_mul a
  have hR := L.root_ne_zero (V.root _ hA) (V.ne _ hA)
  refine ⟨(V.arctan _ hA).comp t h1, mul_ne_zero (inv_ne_zero (V.ne _ hA)) h0,
    L.fn.tan_of _ (by rw [V.cos _ hA]; exact inv_ne_zero hR), ?_, ?_⟩
  · rw [L.fn.tan_eq, V.sin _ hA, V.cos _ hA]
    generalize I.root (1 + (a * t)^2) 2 = r at hR ⊢
    field_simp
  · have hn := V.ne _ hA
    generalize 1 + (a * t)^2 = u at hn ⊢
    field_simp

end OSR.Toolkit.ArctangentCoordinate
