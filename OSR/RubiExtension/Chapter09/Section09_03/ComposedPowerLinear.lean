module

public import OSR.FractionalPower.Semantics
public import OSR.Toolkit.AppellF1
import OSR.Toolkit.AppellF1Calc
import OSR.Toolkit.FactorSlope

@[expose] public section

/-! Two affine letters for a nonlattice monomial and an inner reciprocal. -/

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit Filter Topology

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K → K} {Off : K → Prop}

noncomputable def linearReciprocal (a b c d x : K) : K := a+b/(c+d*x)

def LinearReciprocalStatement (P : PowerExtension I) (F : K → K → K → K → K → K)
    (Off : K → Prop) : Prop :=
  ∀ (a b c d m p t : K),
    c ≠ 0 → a*c+b ≠ 0 → (∀ j : ℤ, m ≠ j) → P.powDefined t m → c+d*t ≠ 0 →
    P.powDefined (linearReciprocal a b c d t) p →
    let Z₁ := fun x => -(d/c)*x
    let Z₂ := fun x => -(a*d/(a*c+b))*x
    Off (Z₁ t) → Off (Z₂ t) →
    HasDerivAt (fun x => P.pow (linearReciprocal a b c d x) p /
      (P.pow (1-Z₁ x) (-p) * P.pow (1-Z₂ x) p) *
      (P.pow x (m+1)/(m+1) * F (m+1) p (-p) (Z₁ x) (Z₂ x)))
      (P.pow t m * P.pow (linearReciprocal a b c d t) p) t

private theorem linear_reciprocal (L : InterpretationLaws I P) (H : AppellF1DerivativeLaws I P F Off)
    (defOff : ∀ z p, Off z → P.powDefined (1-z) p) : LinearReciprocalStatement P F Off := by
  intro a b c d m p t hc ha hm hx hw ht Z₁ Z₂ h₁ h₂
  let N₁ := fun x => 1-Z₁ x
  let N₂ := fun x => 1-Z₂ x
  let W := fun x => c+d*x
  let T := linearReciprocal a b c d
  let Y := fun x => P.pow x (m+1)/(m+1)
  let α := m+1
  let σ := P.pow t m / α
  have hα : ¬IsNonpositiveInteger α := by
    rintro ⟨j, hj⟩
    exact hm (-(j : ℤ)-1) (by dsimp [α] at hj; push_cast; linear_combination hj)
  have hα0 : α ≠ 0 := fun e => hα ⟨0, by simp [e]⟩
  have hx0 := L.pow.ne_zero _ _ hx
  have hX : P.powDefined t (m+1) := L.pow.defined_add_one hx
  have hY : HasDerivAt Y (α*σ) t := by
    refine ((L.pow.hasDerivAt_pow_div hX).div_const (m+1)).congr_deriv ?_
    rw [L.pow.pow_add_one m hx0]
    dsimp [α, σ] at hα0 ⊢
    field_simp [hx0, hα0]
  have hσ : Y t * 1 = σ*t := by
    dsimp [Y, σ, α]
    rw [L.pow.pow_add_one m hx0]
    ring
  have hK := H.hasDerivAt_mul_left (y := Y) (w := fun x => x) (b₁ := p) (b₂ := -p)
      hα (Or.inl h₁) (Or.inl h₂) hY (hasDerivAt_id' t) hσ
  simp only [neg_neg] at hK
  have hn₁ := defOff (Z₁ t) (-p) h₁
  have hn₂ := defOff (Z₂ t) p h₂
  have hl₁ : HasDerivAt N₁ (-(-(d/c))) t := by
    simpa only [mul_one, N₁, Z₁] using ((hasDerivAt_id' t).const_mul (-(d/c))).const_sub 1
  have hl₂ : HasDerivAt N₂ (-(-(a*d/(a*c+b)))) t := by
    simpa only [mul_one, N₂, Z₂] using ((hasDerivAt_id' t).const_mul (-(a*d/(a*c+b)))).const_sub 1
  have H₁ := HasLogarithmicDerivativeAt.of_deriv hl₁ (L.pow.ne_zero _ _ hn₁)
  have H₂ := HasLogarithmicDerivativeAt.of_deriv hl₂ (L.pow.ne_zero _ _ hn₂)
  have hw' : HasDerivAt W (d*1) t := ((hasDerivAt_id' t).const_mul d).const_add c
  have hne : ∀ᶠ x in 𝓝 t, W x ≠ 0 := hw'.continuousAt.eventually_ne hw
  have eq : ∀ᶠ x in 𝓝 t, T x = ((a*c+b)/c)*N₂ x * (N₁ x)⁻¹ := hne.mono fun x hn => by
    dsimp [T, N₁, N₂, Z₁, Z₂, linearReciprocal, W] at hn ⊢
    have hh : 1 - -(d/c)*x = (c+d*x)/c := by field_simp; ring
    rw [hh, inv_div]
    field_simp [ha, hc, hn]
    ring
  have Hc : HasLogarithmicDerivativeAt (fun _ : K => (a*c+b)/c) 0 t :=
    HasLogarithmicDerivativeAt.const (div_ne_zero ha hc) t
  have HP := (((Hc.mul H₂).mul H₁.inv).congr eq).pow L ht
  have HQ := (H₁.pow L hn₁).mul (H₂.pow L hn₂)
  have hR := (HP.mul HQ.inv).hasDerivAt_zero (by ring)
  have hR' : HasDerivAt (fun v => P.pow (T v) p / (P.pow (N₁ v) (-p)*P.pow (N₂ v) p)) 0 t := by
    simpa only [div_eq_mul_inv] using hR
  refine (hR'.fun_mul hK).congr_deriv ?_
  rw [zero_mul, zero_add]
  have h1 := L.alg.ne_zero _ _ hn₁
  have h2 := L.alg.ne_zero _ _ hn₂
  change P.pow (T t) p / (P.pow (N₁ t) (-p)*P.pow (N₂ t) p) *
    ((α*σ)*(P.pow (N₁ t) (-p)*P.pow (N₂ t) p)) = _
  have hprod : α*σ = P.pow t m := by dsimp [σ]; exact mul_div_cancel₀ _ hα0
  rw [hprod]
  change P.pow (N₁ t) (-p) ≠ 0 at h1
  change P.pow (N₂ t) p ≠ 0 at h2
  field_simp [h1, h2]
  exact mul_comm _ _

theorem linear_reciprocal_holds_real :
    LinearReciprocalStatement PowerExtension.real realAppellF1 (· < 1) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ appellF1_allHeadsHaveMeaning_real
  exact linear_reciprocal (P := PowerExtension.realWithHeads E) (.realWithHeads E)
    (.real (by simp) hE) (fun _ _ h => .inl (sub_pos.mpr h))

theorem linear_reciprocal_holds_complex :
    LinearReciprocalStatement PowerExtension.complex appellF1 (fun z => 1-z ∈ Complex.slitPlane) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ appellF1_allHeadsHaveMeaning_complex
  exact linear_reciprocal (P := PowerExtension.complexWithHeads E) (.complexWithHeads E)
    (.complex (by simp) hE) (fun _ _ h => .inl h)

end OSR.RubiExtension.ComposedPowers
