module

public import OSR.Toolkit.AppellF1Calc
public import OSR.Toolkit.LinearCombination
import OSR.RubiExtension.Chapter09.Section09_03.ComposedPowerPositive

@[expose] public section

namespace OSR.RubiExtension.ComposedPowers

open OSR OSR.FractionalPower OSR.Toolkit

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}
  {F : K → K → K → K → K → K} {Off : K → Prop}

/-- Rescale a single affine base without splitting its principal power. -/
theorem affine_power_ratio (L : InterpretationLaws I P) {w : K → K} {t w' a b p : K}
    (ha : a ≠ 0) (hw : HasDerivAt w w' t) (hA : P.powDefined (a+b*w t) p)
    (hN : P.powDefined (1-(-(b/a))*w t) p) :
    HasDerivAt (fun v => P.pow (a+b*w v) p / P.pow (1-(-(b/a))*w v) p) 0 t := by
  let U := fun v => a+b*w v
  let N := fun v => 1-(-(b/a))*w v
  have hU := L.pow.ne_zero _ _ hA
  have hV := L.pow.ne_zero _ _ hN
  have dU : HasDerivAt U (b*w') t := (hw.const_mul b).const_add a
  have dV : HasDerivAt N (-(-(b/a)*w')) t := (hw.const_mul (-(b/a))).const_sub 1
  have e : U t = a*N t := by dsimp [U,N]; field_simp; ring
  have e' : b*w' = a*(-(-(b/a)*w')) := by field_simp
  have hs : b*w' * (U t)⁻¹ = (-(-(b/a)*w')) * (N t)⁻¹ := by
    change U t ≠ 0 at hU
    change N t ≠ 0 at hV
    rw [e', e]
    field_simp
  exact proportional_power_ratio L ((HasLogarithmicDerivativeAt.of_deriv dU hU).congr_logarithmic_derivative hs)
    (HasLogarithmicDerivativeAt.of_deriv dV hV) hA hN

noncomputable def squareAppellMoment (F : K → K → K → K → K → K)
    (j : ℤ) (p q y z₁ z₂ : K) : K :=
  let J := (j : K)+1
  y^(j+1) / J * F (J/2) (-p) (-q) z₁ z₂

private theorem half_odd_nonresonant {j : ℤ} (hj : Even j) :
    ¬IsNonpositiveInteger (((j : K)+1)/2) := by
  rcases hj with ⟨m, hm⟩
  rintro ⟨n, hn⟩
  have e : (j : K)+1 = ((-2*(n : ℤ) : ℤ) : K) := by push_cast; linear_combination 2*hn
  have ee : j+1 = -2*(n : ℤ) := by exact_mod_cast e
  omega

theorem square_appell_moment (H : AppellF1DerivativeLaws I P F Off)
    {j : ℤ} {p q k₁ k₂ y : K} (hj : Even j) (hy : 0 ≤ j ∨ y ≠ 0)
    (h₁ : Off (k₁*y^2)) (h₂ : Off (k₂*y^2)) :
    HasDerivAt (fun v => squareAppellMoment F j p q v (k₁*v^2) (k₂*v^2))
      (y^j * (P.pow (1-k₁*y^2) p * P.pow (1-k₂*y^2) q)) y := by
  let α := ((j : K)+1)/2
  let Y := fun v : K => v^(j+1) / ((j : K)+1)
  have hn := half_odd_nonresonant (K := K) hj
  have hJ : (j : K)+1 ≠ 0 := fun eq => hn ⟨0, by simp [eq]⟩
  have ha : α ≠ 0 := div_ne_zero hJ two_ne_zero
  let σ := y^j/α
  have hy' : y ≠ 0 ∨ 0 ≤ j+1 := hy.elim (fun h => .inr (by omega)) Or.inl
  have hY : HasDerivAt Y (α*σ) y := by
    refine ((hasDerivAt_zpow (j+1) y hy').div_const ((j : K)+1)).congr_deriv ?_
    dsimp [σ]
    rw [Int.add_sub_cancel, Int.cast_add, Int.cast_one, mul_div_cancel_left₀ _ hJ, mul_div_cancel₀ _ ha]
  have hw : HasDerivAt (fun v : K => v^2) (2*y) y := by simpa using hasDerivAt_pow 2 y
  have hσ : Y y * (2*y) = σ*y^2 := by
    by_cases e : y = 0
    · simp [e]
    dsimp [Y, σ, α]
    rw [zpow_add_one₀ e]
    field_simp
  have h := H.hasDerivAt_mul_left (w := fun v : K => v^2) (b₁ := -p) (b₂ := -q) hn (Or.inl h₁) (Or.inl h₂) hY hw hσ
  simpa only [Y, α, σ, squareAppellMoment, neg_neg, mul_div_cancel₀ _ ha] using h

end OSR.RubiExtension.ComposedPowers
