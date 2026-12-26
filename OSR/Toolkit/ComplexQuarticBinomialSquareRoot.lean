module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.QuarticBinomialSquareRoot
import OSR.Toolkit.SqrtRatio

/-!
# The listed branch cuts of the antiderivative of `√(a + b x⁴)/(c + d x⁴)`

For `b c + a d = 0` over ℂ.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The exponent 4 is an integer that is not negative. -/
theorem exists_int_eq_four_iff {𝕜 : Type} [Field 𝕜] {p : Prop} : (∃ n : ℤ, (4 : 𝕜) = n ∧ (n < 0 → p)) ↔ True :=
  ⟨fun _ => trivial, fun _ => ⟨4, by norm_num, fun h => absurd h (by norm_num)⟩⟩

/-- The principal square root of a quartic binomial that is off the cut. -/
theorem complex_sqrt_of_quartic_binomial {a b v : ℂ} (hv : a + b * v ^ 4 ∈ Complex.slitPlane) :
    ComplexFunctions.sqrt (a + b * v ^ 4) ≠ 0 ∧ ∃ W', HasDerivAt (fun v => ComplexFunctions.sqrt (a + b * v ^ 4)) W' v ∧
      2 * ComplexFunctions.sqrt (a + b * v ^ 4) * W' = 4 * b * v ^ 3 := by
  have h0 := Complex.slitPlane_ne_zero hv
  have w0 : ComplexFunctions.sqrt (a + b * v ^ 4) ≠ 0 := fun h => h0 ((complex_sqrt_eq_zero _).1 h)
  have hU : HasDerivAt (fun v : ℂ => a + b * v ^ 4) (b * (4 * v ^ 3)) v := by simpa using (((hasDerivAt_id' v).fun_pow 4).const_mul b).const_add a
  have h2 := complex_sqrt_sq (a + b * v ^ 4)
  simp only [ComplexFunctions.sqrt] at h2 w0 ⊢
  refine ⟨w0, _, hU.cpow_const hv, ?_⟩
  rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
  generalize (a + b * v ^ 4) ^ (_ : ℂ) = w at *
  rw [← h2]
  field_simp

/-- The listed expressions are defined near every point and vary: `ε = 1` for `arctan` and `ε = -1` for `arctanh`. -/
theorem quartic_square_root_varies {ε a b q t : ℂ} (hε : ε ^ 2 = 1) (hq : q ^ 4 = -(a * b)) (a0 : a ≠ 0) (q0 : q ≠ 0)
    (hu : ∀ᶠ v in 𝓝 t, a + b * v ^ 4 ∈ Complex.slitPlane ∨ a + b * v ^ 4 = 0) :
    (∀ᶠ v in 𝓝[≠] t, a + b * v ^ 4 ∈ Complex.slitPlane ∧ ComplexFunctions.sqrt (a + b * v ^ 4) ≠ 0) ∧
      HasNonzeroDerivativeNear t (fun v => 1 + ε * (q * v * (a + ε * (q ^ 2 * v ^ 2)) * (a * ComplexFunctions.sqrt (a + b * v ^ 4))⁻¹) ^ 2) := by
  have ε0 : ε ≠ 0 := fun h => by norm_num [h] at hε
  have hid : HasNonzeroDerivativeNear t (fun v => v) := ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩
  have hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v : ℂ => v) v := .of_forall fun v => differentiableAt_id
  have P0 := hid.eventually_eval_ne_zero hd .X 1 (by simp)
  have P1 := hid.eventually_eval_ne_zero hd (.C a + .C b * .X ^ 4) 0 (by simp [a0])
  have P2 := hid.eventually_eval_ne_zero hd (.C a - .C b * .X ^ 4) 0 (by simp [a0])
  have P3 := hid.eventually_eval_ne_zero hd (.C (a ^ 2) + .C (2 * ε * a * q ^ 2) * .X ^ 2 - .C (q ^ 4) * .X ^ 4) 0 (by simp [a0])
  simp only [Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] at P0 P1 P2 P3
  have near : ∀ᶠ v in 𝓝[≠] t, a + b * v ^ 4 ∈ Complex.slitPlane ∧ ComplexFunctions.sqrt (a + b * v ^ 4) ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds hu, P1] with v h1 h2
    exact ⟨h1.resolve_right h2, fun h => h2 ((complex_sqrt_eq_zero _).1 h)⟩
  refine ⟨near, deriv fun v => 1 + ε * (q * v * (a + ε * (q ^ 2 * v ^ 2)) * (a * ComplexFunctions.sqrt (a + b * v ^ 4))⁻¹) ^ 2, ?_⟩
  filter_upwards [near, P0, P2, P3] with v ⟨hv, w0⟩ v0 m0 k0
  obtain ⟨-, W', hW, e⟩ := complex_sqrt_of_quartic_binomial hv
  have hw := complex_sqrt_sq (a + b * v ^ 4)
  have dN : HasDerivAt (fun v => q * v * (a + ε * (q ^ 2 * v ^ 2))) (q * (a + ε * (3 * q ^ 2 * v ^ 2))) v := by
    refine (((hasDerivAt_id' v).const_mul q).fun_mul (((((hasDerivAt_id' v).fun_pow 2).const_mul (q ^ 2)).const_mul ε).const_add a)).congr_deriv ?_
    push_cast; ring
  have D0 : a * ComplexFunctions.sqrt (a + b * v ^ 4) ≠ 0 := mul_ne_zero a0 w0
  have dA := (((dN.fun_mul ((hW.const_mul a).fun_inv D0)).fun_pow 2).const_mul ε).const_add 1
  refine ⟨dA.differentiableAt.hasDerivAt, ?_⟩
  rw [dA.deriv]
  obtain ⟨z0, E0, s⟩ := quartic_square_root_slope hε hq hw e a0 w0 m0
  clear dA dN hW
  generalize ComplexFunctions.sqrt (a + b * v ^ 4) = w at *
  have key : q * (a + ε * (3 * q ^ 2 * v ^ 2)) * (a * w) - q * v * (a + ε * (q ^ 2 * v ^ 2)) * (a * W') ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at s
    refine mul_ne_zero (mul_ne_zero q0 ?_) (inv_ne_zero (mul_ne_zero D0 m0)) s.symm
    intro h1; exact k0 (by linear_combination h1)
  have N0 : q * v * (a + ε * (q ^ 2 * v ^ 2)) ≠ 0 := mul_ne_zero (mul_ne_zero q0 v0) z0
  generalize q * v * (a + ε * (q ^ 2 * v ^ 2)) = N at *
  generalize q * (a + ε * (3 * q ^ 2 * v ^ 2)) = N' at *
  refine mul_ne_zero ε0 (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (mul_ne_zero N0 (inv_ne_zero D0)))) ?_)
  generalize a * w = D at *
  generalize a * W' = D' at *
  rw [show N' * D⁻¹ + N * (-D' / D ^ 2) = (N' * D - N * D') * (D ^ 2)⁻¹ by field_simp; ring]
  exact mul_ne_zero key (inv_ne_zero (pow_ne_zero 2 D0))

end OSR.Toolkit
