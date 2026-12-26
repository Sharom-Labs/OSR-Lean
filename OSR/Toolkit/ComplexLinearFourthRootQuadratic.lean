module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexFourthRootQuadratic
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.LinearFourthRootQuadratic

/-!
# The listed branch cuts of the antiderivatives of `(a + b x²)^(-1/4)/(c + d x)` and `x (a + b x²)^(-3/4)/(c + d x)`

For `b c² + 2 a d² = 0` over ℂ.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The arguments of the two inverse functions are defined near every point, and the listed expressions vary: `ε = 1` for `arctan` and `ε = -1` for `arctanh`. -/
theorem linear_fourth_root_varies {ε a b c d q t : ℂ} (hε : ε ^ 2 = 1) (hq : q ^ 4 = -a) (h : b * c ^ 2 + 2 * a * d ^ 2 = 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0)
    (q0 : q ≠ 0) (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 2 ∈ Complex.slitPlane) :
    (∀ᶠ v in 𝓝[≠] t, q ^ 2 * (c + d * v) - ε * (c * ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2) ≠ 0) ∧
      HasNonzeroDerivativeNear t (fun v => 1 + ε * (c * q * (a + b * v ^ 2) ^ (4⁻¹ : ℂ) * (q ^ 2 * (c + d * v) - ε * (c * ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2))⁻¹) ^ 2) := by
  have a0 : a ≠ 0 := by rw [← neg_ne_zero, ← hq]; exact pow_ne_zero 4 q0
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have hid : HasNonzeroDerivativeNear t (fun v => v) := ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v : ℂ => v) v := .of_forall fun v => differentiableAt_id
  have P1 := hid.eventually_eval_ne_zero hd (.C (2 * c ^ 2) + .C (2 * c * d) * .X - .C (d ^ 2) * .X ^ 2) 0 (by simp [c0])
  have P2 := hid.eventually_eval_ne_zero hd (.C (d ^ 2) * .X ^ 2 - .C (c ^ 2)) 0 (by simp [c0])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at P1 P2
  have P3 := eventually_ne_zero_linear c d0 t
  have D0 : ∀ v, a + b * v ^ 2 ∈ Complex.slitPlane → 2 * c ^ 2 + 2 * c * d * v - d ^ 2 * v ^ 2 ≠ 0 →
      q ^ 2 * (c + d * v) - ε * (c * ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2) ≠ 0 := fun v hv h1 h0 => by
    have hw := complex_fourth_root_pow_four (a + b * v ^ 2)
    generalize (a + b * v ^ 2) ^ (4⁻¹ : ℂ) = w at *
    refine mul_ne_zero (neg_ne_zero.2 a0) h1 ?_
    linear_combination (q ^ 2 * (c + d * v) + ε * (c * w ^ 2)) * h0 + c ^ 2 * w ^ 4 * hε + c ^ 2 * hw - (c + d * v) ^ 2 * hq + v ^ 2 * h
  refine ⟨?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hu, P1] with v hv h1 using D0 v hv h1
  refine ⟨deriv fun v => 1 + ε * (c * q * (a + b * v ^ 2) ^ (4⁻¹ : ℂ) * (q ^ 2 * (c + d * v) - ε * (c * ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2))⁻¹) ^ 2, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hu, P1, P2, P3] with v hv h1 h2 L0
  have D1 := D0 v hv h1
  obtain ⟨w0, W', hW, e⟩ := complex_fourth_root_of_quadratic hv
  have hw := complex_fourth_root_pow_four (a + b * v ^ 2)
  have dD : HasDerivAt (fun v => q ^ 2 * (c + d * v) - ε * (c * ((a + b * v ^ 2) ^ (4⁻¹ : ℂ)) ^ 2)) (q ^ 2 * d - ε * (c * (2 * (a + b * v ^ 2) ^ (4⁻¹ : ℂ) * W'))) v := by
    simpa using ((((hasDerivAt_id' v).const_mul d).const_add c).const_mul (q ^ 2)).fun_sub (((hW.fun_pow 2).const_mul c).const_mul ε)
  have dA := ((((hW.const_mul (c * q)).fun_mul (dD.fun_inv D1)).fun_pow 2).const_mul ε).const_add 1
  refine ⟨dA.differentiableAt.hasDerivAt, ?_⟩
  rw [dA.deriv]
  obtain ⟨E1, E2, s1, s2⟩ := linear_fourth_root_slopes hq h c0 q0 w0 L0 hw e
  clear dA dD hW
  generalize (a + b * v ^ 2) ^ (4⁻¹ : ℂ) = w at *
  have F : (q ^ 2 * d * v + c * w ^ 2) * (q ^ 2 * d * v - c * w ^ 2) ≠ 0 := by
    rw [show (q ^ 2 * d * v + c * w ^ 2) * (q ^ 2 * d * v - c * w ^ 2) = a * (d ^ 2 * v ^ 2 - c ^ 2) by
      linear_combination d ^ 2 * v ^ 2 * hq - c ^ 2 * hw - v ^ 2 * h]
    exact mul_ne_zero a0 h2
  have key : c * q * W' * (q ^ 2 * (c + d * v) - ε * (c * w ^ 2)) - c * q * w * (q ^ 2 * d - ε * (c * (2 * w * W'))) ≠ 0 := by
    intro h0
    rcases mul_self_eq_one_iff.1 ((sq ε).symm.trans hε) with rfl | rfl
    · rw [one_mul, one_mul] at h0
      rw [h0, zero_mul] at s1
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero d0 q0) (left_ne_zero_of_mul F)) (inv_ne_zero (mul_ne_zero (mul_ne_zero c0 L0) (pow_ne_zero 3 w0))) ?_
      rw [s1]; ring
    · rw [neg_one_mul, neg_one_mul, sub_neg_eq_add, sub_neg_eq_add] at h0
      rw [h0, zero_mul] at s2
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero d0 q0) (right_ne_zero_of_mul F)) (inv_ne_zero (mul_ne_zero (mul_ne_zero c0 L0) (pow_ne_zero 3 w0))) s2.symm
  have N0 : c * q * w ≠ 0 := mul_ne_zero (mul_ne_zero c0 q0) w0
  generalize q ^ 2 * (c + d * v) - ε * (c * w ^ 2) = D at *
  generalize q ^ 2 * d - ε * (c * (2 * w * W')) = D' at *
  refine mul_ne_zero ε0 (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero N0 (inv_ne_zero D1)))) ?_)
  rw [show c * q * W' * D⁻¹ + c * q * w * (-D' / D ^ 2) = (c * q * W' * D - c * q * w * D') * (D ^ 2)⁻¹ by field_simp; ring]
  exact mul_ne_zero key (inv_ne_zero (pow_ne_zero 2 D1))

end OSR.Toolkit
