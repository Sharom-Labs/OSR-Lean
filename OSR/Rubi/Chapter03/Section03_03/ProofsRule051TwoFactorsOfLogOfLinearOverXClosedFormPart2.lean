module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRule051
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmRatios
import OSR.Toolkit.PolyLog
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: the product of two logarithms over ℝ

`hasDerivAt_log_mul_log_div_primitive` differentiates RUBI's result for any pair of functions with the derivatives of `Li₂` and `Li₃` in the
place of the polylogarithms. `hasPolylogarithmDerivatives_li` and `hasPolylogarithmDerivatives_reflected` are two such pairs, for `z < 1` and for `z > 0`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "Li" => Heads.realPolyLog

/-- `g₂` and `g₃` have the derivatives of `Li₂` and `Li₃` at `z`, with the logarithm of an absolute value. -/
def Section03_03.HasPolylogarithmDerivatives (g₂ g₃ : ℝ → ℝ) (z : ℝ) : Prop :=
  HasDerivAt g₂ (-Real.log (1 + -z) * z⁻¹) z ∧ HasDerivAt g₃ (g₂ z * z⁻¹) z

theorem Section03_03.deriv_li_two {z : ℝ} (h : z < 1) (h0 : z ≠ 0) : HasDerivAt (Li 2) (-Real.log (1 + -z) * z⁻¹) z := by
  refine (Heads.hasDerivAt_realPolyLog 2 h h0).congr_deriv ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Heads.realPolyLog_one h, div_eq_mul_inv, sub_eq_add_neg]

theorem Section03_03.deriv_li_three {z : ℝ} (h : z < 1) (h0 : z ≠ 0) : HasDerivAt (Li 3) (Li 2 z * z⁻¹) z := by
  refine (Heads.hasDerivAt_realPolyLog 3 h h0).congr_deriv ?_
  rw [show (3 : ℝ) - 1 = 2 by norm_num, div_eq_mul_inv]

theorem Section03_03.hasPolylogarithmDerivatives_li {z : ℝ} (h : z < 1) (h0 : z ≠ 0) : HasPolylogarithmDerivatives (Li 2) (Li 3) z := ⟨deriv_li_two h h0, deriv_li_three h h0⟩

theorem Section03_03.one_sub_inv_lt_one {z : ℝ} (h : 0 < z) : 1 + -z⁻¹ < 1 := by linarith [inv_pos.2 h]

theorem Section03_03.deriv_one_sub (z : ℝ) : HasDerivAt (fun z : ℝ => 1 + -z) (-1) z := (hasDerivAt_id' z).fun_neg.const_add 1

theorem Section03_03.deriv_one_sub_inv {z : ℝ} (h : z ≠ 0) : HasDerivAt (fun z : ℝ => 1 + -z⁻¹) (z⁻¹ * z⁻¹) z :=
  ((hasDerivAt_inv h).fun_neg.const_add 1).congr_deriv (by field_simp)

/-- **Landen's identity** for the dilogarithm. -/
theorem Section03_03.li_two_landen {z : ℝ} (h : 0 < z) : Li 2 (1 + -z⁻¹) = -Li 2 (1 + -z) + -(2⁻¹ * Real.log z ^ 2) := by
  have D : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun z => Li 2 (1 + -z⁻¹) + Li 2 (1 + -z) + 2⁻¹ * Real.log z ^ 2) 0 s := by
    intro s hs
    have s0 : s ≠ 0 := (show 0 < s from hs).ne'
    have hl := ((Real.hasDerivAt_log s0).fun_pow 2).const_mul (2⁻¹ : ℝ)
    by_cases h1 : s = 1
    · subst h1
      have h2 : HasDerivAt (Li 2) (deriv (Li 2) 0) 0 := by
        have h := (Heads.differentiableAt_complexPolyLog (2 : ℝ)
          (Heads.ofReal_mem_polyLogPlane.2 zero_lt_one)).hasDerivAt.real_of_complex
        exact DifferentiableAt.hasDerivAt h.differentiableAt
      have z1 : (1 : ℝ) + -1⁻¹ = 0 := by norm_num
      have z2 : (1 : ℝ) + -1 = 0 := by norm_num
      have h3 := HasDerivAt.comp (h₂ := Li 2) (1 : ℝ) (h₂' := deriv (Li 2) 0) (by rw [z1]; exact h2) (deriv_one_sub_inv one_ne_zero)
      have h4 := HasDerivAt.comp (h₂ := Li 2) (1 : ℝ) (h₂' := deriv (Li 2) 0) (by rw [z2]; exact h2) (deriv_one_sub 1)
      exact ((h3.fun_add h4).fun_add hl).congr_deriv (by simp)
    · have e1 : 1 + -s ≠ 0 := fun h => h1 (by linarith)
      have e2 : 1 + -s⁻¹ ≠ 0 := fun h => h1 (inv_eq_one.1 (by linarith))
      have h3 := (deriv_li_two (one_sub_inv_lt_one hs) e2).comp s (deriv_one_sub_inv s0)
      have h4 := (deriv_li_two (z := 1 + -s) (by linarith [show 0 < s from hs]) e1).comp s (deriv_one_sub s)
      refine ((h3.fun_add h4).fun_add hl).congr_deriv ?_
      have e3 : -1 + s ≠ 0 := fun h => h1 (by linarith)
      have e4 : (1 + -s⁻¹) = (-1 + s) * s⁻¹ := by field_simp; ring
      have e5 : 1 + -s = -(-1 + s) := by ring
      rw [show 1 + -(1 + -s⁻¹) = s⁻¹ by ring, show 1 + -(1 + -s) = s by ring, Real.log_inv, e4, e5]
      generalize Real.log s = l
      generalize hw : -1 + s = w at *
      obtain rfl : s = w + 1 := by linarith
      field_simp
      ring
  have h1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (D s hs).differentiableAt.differentiableWithinAt) (fun s hs => (D s hs).deriv) h
    (show (1 : ℝ) ∈ Set.Ioi 0 from one_pos)
  simp [Heads.realPolyLog_zero_right] at h1
  linarith

/-- For `z > 0`, on both sides of `z = 1`. -/
theorem Section03_03.hasPolylogarithmDerivatives_reflected {z : ℝ} (h : 0 < z) (h1 : 1 + -z ≠ 0) :
    HasPolylogarithmDerivatives (fun z => -Li 2 (1 + -z) + -(Real.log z * Real.log (1 + -z)))
      (fun z => -Li 3 (1 + -z) + -Li 3 (1 + -z⁻¹) + (6⁻¹ * Real.log z ^ 3 + -(2⁻¹ * Real.log z ^ 2 * Real.log (1 + -z))))
      z := by
  have z0 := h.ne'
  have e2 : 1 + -z⁻¹ = -(1 + -z) * z⁻¹ := by field_simp; ring
  have e3 : 1 + -z⁻¹ ≠ 0 := by rw [e2]; exact mul_ne_zero (neg_ne_zero.2 h1) (inv_ne_zero z0)
  have hl := Real.hasDerivAt_log z0
  have hm := hasDerivAt_fun_comp (f := fun z => 1 + -z) (Real.hasDerivAt_log h1) (deriv_one_sub z)
  have a2 := (deriv_li_two (z := 1 + -z) (by linarith) h1).comp z (deriv_one_sub z)
  have a3 := (deriv_li_three (z := 1 + -z) (by linarith) h1).comp z (deriv_one_sub z)
  have b3 := (deriv_li_three (one_sub_inv_lt_one h) e3).comp z (deriv_one_sub_inv z0)
  refine ⟨(a2.fun_neg.fun_add (hl.fun_mul hm).fun_neg).congr_deriv ?_, ((a3.fun_neg.fun_add b3.fun_neg).fun_add
    (((hl.fun_pow 3).const_mul (6⁻¹ : ℝ)).fun_add
      (((hl.fun_pow 2).const_mul (2⁻¹ : ℝ)).fun_mul hm).fun_neg)).congr_deriv ?_⟩
  · rw [show 1 + -(1 + -z) = z by ring]
    ring
  · beta_reduce
    rw [li_two_landen h, e2]
    generalize Real.log (1 + -z) = m, Real.log z = l, Li 2 (1 + -z) = k
    generalize hw : 1 + -z = w at *
    obtain rfl : z = 1 - w := by linarith
    field_simp
    ring

theorem Section03_03.HasPolylogarithmDerivatives.comp {g₂ g₃ f : ℝ → ℝ} {ρ t : ℝ} (h : HasPolylogarithmDerivatives g₂ g₃ (f t)) (h0 : f t ≠ 0)
    (hf : HasDerivAt f (f t * ρ) t) : HasDerivAt (fun x => g₂ (f x)) (-Real.log (1 + -f t) * ρ) t ∧
      HasDerivAt (fun x => g₃ (f x)) (g₂ (f t) * ρ) t :=
  ⟨(h.1.comp t hf).congr_deriv (by field_simp), (h.2.comp t hf).congr_deriv (by field_simp)⟩

theorem Section03_03.hasDerivAt_log_of_logarithmic_derivative {f : ℝ → ℝ} {ρ t : ℝ} (hf : HasDerivAt f (f t * ρ) t) (h0 : f t ≠ 0) :
    HasDerivAt (fun x => Real.log (f x)) ρ t :=
  (hasDerivAt_fun_comp (f := f) (Real.hasDerivAt_log h0) hf).congr_deriv (by field_simp)

/-- The derivative of RUBI's result, for any pairs in the place of the polylogarithms. -/
theorem Section03_03.hasDerivAt_log_mul_log_div_primitive {a b c d t : ℝ} {u₂ u₃ v₂ v₃ w₂ w₃ z₂ z₃ : ℝ → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hD : b * c + -(a * d) ≠ 0) (ht : t ≠ 0) (hA : a + b * t ≠ 0) (hC : c + d * t ≠ 0)
    (hu : HasPolylogarithmDerivatives u₂ u₃ (1 + b * t * a⁻¹)) (hv : HasPolylogarithmDerivatives v₂ v₃ (1 + d * t * c⁻¹))
    (hw : HasPolylogarithmDerivatives w₂ w₃ (d * (a + b * t) * (b * (c + d * t))⁻¹))
    (hz : HasPolylogarithmDerivatives z₂ z₃ (c * (a + b * t) * (a * (c + d * t))⁻¹)) :
    HasDerivAt (fun x => Real.log (-(b * x * a⁻¹)) * Real.log (a + b * x) * Real.log (c + d * x) +
      -(2⁻¹ * (Real.log (-(b * x * a⁻¹)) + -Real.log (-(d * x * c⁻¹))) *
        (Real.log (a + b * x) + Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹)) ^ 2) +
      2⁻¹ * (Real.log (-(b * x * a⁻¹)) + -Real.log (-(b * c + -(a * d)) * x * (a * (c + d * x))⁻¹) +
        Real.log ((b * c + -(a * d)) * (b * (c + d * x))⁻¹)) * Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹) ^ 2 +
      (Real.log (c + d * x) + -Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹)) * u₂ (1 + b * x * a⁻¹) +
      (Real.log (a + b * x) + Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹)) * v₂ (1 + d * x * c⁻¹) +
      -(Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹) * w₂ (d * (a + b * x) * (b * (c + d * x))⁻¹)) +
      Real.log (a * (c + d * x) * (c * (a + b * x))⁻¹) * z₂ (c * (a + b * x) * (a * (c + d * x))⁻¹) +
      -u₃ (1 + b * x * a⁻¹) + -v₃ (1 + d * x * c⁻¹) + -w₃ (d * (a + b * x) * (b * (c + d * x))⁻¹) +
      z₃ (c * (a + b * x) * (a * (c + d * x))⁻¹))
      (Real.log (a + b * t) * Real.log (c + d * t) * t⁻¹) t := by
  have ra := log_deriv_linear hA
  have rc := log_deriv_linear hC
  have rx : HasDerivAt (fun x : ℝ => x) (t * t⁻¹) t := (hasDerivAt_id' t).congr_deriv (mul_inv_cancel₀ ht).symm
  have ru : HasDerivAt (fun x => 1 + b * x * a⁻¹) ((1 + b * t * a⁻¹) * (b * (a + b * t)⁻¹)) t :=
    ((((hasDerivAt_id' t).const_mul b).mul_const a⁻¹).const_add 1).congr_deriv (by field_simp)
  have rv : HasDerivAt (fun x => 1 + d * x * c⁻¹) ((1 + d * t * c⁻¹) * (d * (c + d * t)⁻¹)) t :=
    ((((hasDerivAt_id' t).const_mul d).mul_const c⁻¹).const_add 1).congr_deriv (by field_simp)
  have hbC := mul_ne_zero hb hC
  have haC := mul_ne_zero ha hC
  have hcA := mul_ne_zero hc hA
  have rw' := log_deriv_mul (log_deriv_const_mul d ra) (log_deriv_inv (log_deriv_const_mul b rc) hbC)
  have rz := log_deriv_mul (log_deriv_const_mul c ra) (log_deriv_inv (log_deriv_const_mul a rc) haC)
  have rl := log_deriv_mul (log_deriv_const_mul a rc) (log_deriv_inv (log_deriv_const_mul c ra) hcA)
  have r1 : HasDerivAt (fun x => -(b * x * a⁻¹)) (-(b * t * a⁻¹) * t⁻¹) t :=
    (((hasDerivAt_id' t).const_mul b).mul_const a⁻¹).fun_neg.congr_deriv (by field_simp)
  have r2 : HasDerivAt (fun x => -(d * x * c⁻¹)) (-(d * t * c⁻¹) * t⁻¹) t :=
    (((hasDerivAt_id' t).const_mul d).mul_const c⁻¹).fun_neg.congr_deriv (by field_simp)
  have r3 := log_deriv_const_mul (b * c + -(a * d)) (log_deriv_inv (log_deriv_const_mul b rc) hbC)
  have r4 := log_deriv_mul (log_deriv_const_mul (-(b * c + -(a * d))) rx) (log_deriv_inv (log_deriv_const_mul a rc) haC)
  have n1 : -(b * t * a⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hb ht) (inv_ne_zero ha))
  have n2 : -(d * t * c⁻¹) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (mul_ne_zero hd ht) (inv_ne_zero hc))
  have la := hasDerivAt_log_of_logarithmic_derivative ra hA
  have lc := hasDerivAt_log_of_logarithmic_derivative rc hC
  have ll := hasDerivAt_log_of_logarithmic_derivative rl (mul_ne_zero (mul_ne_zero ha hC) (inv_ne_zero hcA))
  have l1 := hasDerivAt_log_of_logarithmic_derivative r1 n1
  have l2 := hasDerivAt_log_of_logarithmic_derivative r2 n2
  have l3 := hasDerivAt_log_of_logarithmic_derivative r3 (mul_ne_zero hD (inv_ne_zero hbC))
  have l4 := hasDerivAt_log_of_logarithmic_derivative r4 (mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) ht) (inv_ne_zero haC))
  have hu := hu.comp (f := fun x => 1 + b * x * a⁻¹) (by
    rw [show 1 + b * t * a⁻¹ = (a + b * t) * a⁻¹ by field_simp]; exact mul_ne_zero hA (inv_ne_zero ha)) ru
  have hv := hv.comp (f := fun x => 1 + d * x * c⁻¹) (by
    rw [show 1 + d * t * c⁻¹ = (c + d * t) * c⁻¹ by field_simp]; exact mul_ne_zero hC (inv_ne_zero hc)) rv
  have hw := hw.comp (f := fun x => d * (a + b * x) * (b * (c + d * x))⁻¹)
    (mul_ne_zero (mul_ne_zero hd hA) (inv_ne_zero hbC)) rw'
  have hz := hz.comp (f := fun x => c * (a + b * x) * (a * (c + d * x))⁻¹)
    (mul_ne_zero hcA (inv_ne_zero haC)) rz
  have e1 : 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) := by ring
  have e2 : 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) := by ring
  have e3 : 1 + -(d * (a + b * t) * (b * (c + d * t))⁻¹) = (b * c + -(a * d)) * (b * (c + d * t))⁻¹ := by
    linear_combination -(mul_inv_cancel₀ hbC)
  have e4 : 1 + -(c * (a + b * t) * (a * (c + d * t))⁻¹) = -(b * c + -(a * d)) * t * (a * (c + d * t))⁻¹ := by
    linear_combination -(mul_inv_cancel₀ haC)
  beta_reduce at hu hv hw hz
  rw [e1] at hu
  rw [e2] at hv
  rw [e3] at hw
  rw [e4] at hz
  have r := (l1.fun_mul la).fun_mul lc
  have r := r.fun_add (((((l1.fun_add l2.fun_neg).const_mul (2⁻¹ : ℝ)).fun_mul ((la.fun_add ll).fun_pow 2)).fun_neg))
  have r := r.fun_add (((((l1.fun_add l4.fun_neg).fun_add l3).const_mul (2⁻¹ : ℝ)).fun_mul (ll.fun_pow 2)))
  have r := r.fun_add (((lc.fun_add ll.fun_neg).fun_mul hu.1))
  have r := r.fun_add (((la.fun_add ll).fun_mul hv.1))
  have r := r.fun_add ((ll.fun_mul hw.1).fun_neg)
  have r := r.fun_add ((ll.fun_mul hz.1))
  have r := r.fun_add (hu.2.fun_neg)
  have r := r.fun_add (hv.2.fun_neg)
  have r := r.fun_add (hw.2.fun_neg)
  have r := r.fun_add (hz.2)
  refine r.congr_deriv ?_
  simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  ring

/-- The four arguments of the polylogarithms, and what is left of 1. -/
theorem Section03_03.polylogarithm_arguments_eq {a b c d x : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hA : 0 < a + b * x) (hC : 0 < c + d * x) :
    1 + b * x * a⁻¹ = a * ((a + b * x) * (a ^ 2)⁻¹) ∧ 1 + d * x * c⁻¹ = c * ((c + d * x) * (c ^ 2)⁻¹) ∧
      d * (a + b * x) * (b * (c + d * x))⁻¹ = b * d * ((a + b * x) * (b ^ 2 * (c + d * x))⁻¹) ∧
      c * (a + b * x) * (a * (c + d * x))⁻¹ = a * c * ((a + b * x) * (a ^ 2 * (c + d * x))⁻¹) ∧
      1 + -(d * (a + b * x) * (b * (c + d * x))⁻¹) = (b * c + -(a * d)) * (b * (c + d * x))⁻¹ ∧
      1 + -(c * (a + b * x) * (a * (c + d * x))⁻¹) = -(b * c + -(a * d)) * x * (a * (c + d * x))⁻¹ := by
  have hA := hA.ne'
  have hC := hC.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · field_simp
  · field_simp
  · linear_combination -(mul_inv_cancel₀ (mul_ne_zero hb hC))
  · linear_combination -(mul_inv_cancel₀ (mul_ne_zero ha hC))

/-- RUBI 3.3 #41 over ℝ, where `a`, `c`, and `b d` are positive. -/
theorem rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm_holds_real : rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm.HoldsForAllExponentsWithHeads rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have pl := PolyLogDerivativeLaws.real (HeadInterpretation.Admits.of_single_head hE (by simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm.heads]))
    have hlt : ∀ x y, (FieldInterpretation.real.withHeadInterpretation E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (FieldInterpretation.real.withHeadInterpretation E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExtension.realWithHeads E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc, hbd⟩ := hcs
    have hac := mul_pos ha hc
    have a0 := ha.ne'
    have c0 := hc.ne'
    have b0 := left_ne_zero_of_mul hbd.ne'
    have d0 := right_ne_zero_of_mul hbd.ne'
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExtension.realWithHeads E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 0 < 1 + b * v * a⁻¹ ∧ 0 < 1 + d * v * c⁻¹ ∧ 0 < d * (a + b * v) * (b * (c + d * v))⁻¹ ∧ 0 < c * (a + b * v) * (a * (c + d * v))⁻¹ ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Section03_03.polylogarithm_arguments_eq a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_pos ha p1, mul_pos hc p2, mul_pos hbd p3, mul_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou : 1 + -(1 + b * v * a⁻¹) < 1 := by linarith
      have iu := Section03_03.one_sub_inv_lt_one qu
      have nu : 1 + -(1 + b * v * a⁻¹) ≠ 0 := fun h => m1 (by linarith)
      have ov : 1 + -(1 + d * v * c⁻¹) < 1 := by linarith
      have iv := Section03_03.one_sub_inv_lt_one qv
      have nv : 1 + -(1 + d * v * c⁻¹) ≠ 0 := fun h => m2 (by linarith)
      have ow : 1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) < 1 := by linarith
      have iw := Section03_03.one_sub_inv_lt_one qw
      have oz : 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) < 1 := by linarith
      have iz := Section03_03.one_sub_inv_lt_one qz
      simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, pl.dom, abs_defined_real, ln_defined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, qu, iu, nu, qu.ne', ov, qv, iv, nv, qv.ne', ow, qw, iw, nw, qw.ne', oz, qz, iz, nz, qz.ne']
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := Section03_03.hasDerivAt_log_mul_log_div_primitive a0 b0 c0 d0 hD v0 A0 C0
        (Section03_03.hasPolylogarithmDerivatives_reflected qu nu) (Section03_03.hasPolylogarithmDerivatives_reflected qv nv) (Section03_03.hasPolylogarithmDerivatives_reflected qw nw) (Section03_03.hasPolylogarithmDerivatives_reflected qz nz)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm, evalWithPowers, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealForm, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

/-- RUBI 3.3 #41 over ℝ, where `a` and `c` are positive and `b d` is negative. -/
theorem rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes_holds_real : rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes.HoldsForAllExponentsWithHeads rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have pl := PolyLogDerivativeLaws.real (HeadInterpretation.Admits.of_single_head hE (by simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes.heads]))
    have hlt : ∀ x y, (FieldInterpretation.real.withHeadInterpretation E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (FieldInterpretation.real.withHeadInterpretation E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExtension.realWithHeads E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc, hbd⟩ := hcs
    have hac := mul_pos ha hc
    have a0 := ha.ne'
    have c0 := hc.ne'
    have b0 := left_ne_zero_of_mul hbd.ne
    have d0 := right_ne_zero_of_mul hbd.ne
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExtension.realWithHeads E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 0 < 1 + b * v * a⁻¹ ∧ 0 < 1 + d * v * c⁻¹ ∧ d * (a + b * v) * (b * (c + d * v))⁻¹ < 0 ∧ 0 < c * (a + b * v) * (a * (c + d * v))⁻¹ ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Section03_03.polylogarithm_arguments_eq a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_pos ha p1, mul_pos hc p2, mul_neg_of_neg_of_pos hbd p3, mul_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou : 1 + -(1 + b * v * a⁻¹) < 1 := by linarith
      have iu := Section03_03.one_sub_inv_lt_one qu
      have nu : 1 + -(1 + b * v * a⁻¹) ≠ 0 := fun h => m1 (by linarith)
      have ov : 1 + -(1 + d * v * c⁻¹) < 1 := by linarith
      have iv := Section03_03.one_sub_inv_lt_one qv
      have nv : 1 + -(1 + d * v * c⁻¹) ≠ 0 := fun h => m2 (by linarith)
      have ow := qw.trans one_pos
      have oz : 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) < 1 := by linarith
      have iz := Section03_03.one_sub_inv_lt_one qz
      simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, pl.dom, abs_defined_real, ln_defined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, qu, iu, nu, qu.ne', ov, qv, iv, nv, qv.ne', ow, oz, qz, iz, nz, qz.ne']
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := Section03_03.hasDerivAt_log_mul_log_div_primitive a0 b0 c0 d0 hD v0 A0 C0
        (Section03_03.hasPolylogarithmDerivatives_reflected qu nu) (Section03_03.hasPolylogarithmDerivatives_reflected qv nv) (Section03_03.hasPolylogarithmDerivatives_li (qw.trans one_pos) qw.ne) (Section03_03.hasPolylogarithmDerivatives_reflected qz nz)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes, evalWithPowers, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeSlopes, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

/-- RUBI 3.3 #41 over ℝ, where `a` and `b d` are positive and `c` is negative. -/
theorem rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants_holds_real : rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants.HoldsForAllExponentsWithHeads rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have pl := PolyLogDerivativeLaws.real (HeadInterpretation.Admits.of_single_head hE (by simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants.heads]))
    have hlt : ∀ x y, (FieldInterpretation.real.withHeadInterpretation E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (FieldInterpretation.real.withHeadInterpretation E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExtension.realWithHeads E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc, hbd⟩ := hcs
    have hac := mul_neg_of_pos_of_neg ha hc
    have a0 := ha.ne'
    have c0 := hc.ne
    have b0 := left_ne_zero_of_mul hbd.ne'
    have d0 := right_ne_zero_of_mul hbd.ne'
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExtension.realWithHeads E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 0 < 1 + b * v * a⁻¹ ∧ 1 + d * v * c⁻¹ < 0 ∧ 0 < d * (a + b * v) * (b * (c + d * v))⁻¹ ∧ c * (a + b * v) * (a * (c + d * v))⁻¹ < 0 ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Section03_03.polylogarithm_arguments_eq a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_pos ha p1, mul_neg_of_neg_of_pos hc p2, mul_pos hbd p3, mul_neg_of_neg_of_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou : 1 + -(1 + b * v * a⁻¹) < 1 := by linarith
      have iu := Section03_03.one_sub_inv_lt_one qu
      have nu : 1 + -(1 + b * v * a⁻¹) ≠ 0 := fun h => m1 (by linarith)
      have ov := qv.trans one_pos
      have ow : 1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) < 1 := by linarith
      have iw := Section03_03.one_sub_inv_lt_one qw
      have oz := qz.trans one_pos
      simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, pl.dom, abs_defined_real, ln_defined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, qu, iu, nu, qu.ne', ov, ow, qw, iw, nw, qw.ne', oz]
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := Section03_03.hasDerivAt_log_mul_log_div_primitive a0 b0 c0 d0 hD v0 A0 C0
        (Section03_03.hasPolylogarithmDerivatives_reflected qu nu) (Section03_03.hasPolylogarithmDerivatives_li (qv.trans one_pos) qv.ne) (Section03_03.hasPolylogarithmDerivatives_reflected qw nw) (Section03_03.hasPolylogarithmDerivatives_li (qz.trans one_pos) qz.ne)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants, evalWithPowers, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstants, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

/-- RUBI 3.3 #41 over ℝ, where `a` is positive and `c` and `b d` are negative. -/
theorem rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes_holds_real : rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes.HoldsForAllExponentsWithHeads rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have pl := PolyLogDerivativeLaws.real (HeadInterpretation.Admits.of_single_head hE (by simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes.heads]))
    have hlt : ∀ x y, (FieldInterpretation.real.withHeadInterpretation E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (FieldInterpretation.real.withHeadInterpretation E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExtension.realWithHeads E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc, hbd⟩ := hcs
    have hac := mul_neg_of_pos_of_neg ha hc
    have a0 := ha.ne'
    have c0 := hc.ne
    have b0 := left_ne_zero_of_mul hbd.ne
    have d0 := right_ne_zero_of_mul hbd.ne
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExtension.realWithHeads E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 0 < 1 + b * v * a⁻¹ ∧ 1 + d * v * c⁻¹ < 0 ∧ d * (a + b * v) * (b * (c + d * v))⁻¹ < 0 ∧ c * (a + b * v) * (a * (c + d * v))⁻¹ < 0 ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Section03_03.polylogarithm_arguments_eq a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_pos ha p1, mul_neg_of_neg_of_pos hc p2, mul_neg_of_neg_of_pos hbd p3, mul_neg_of_neg_of_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou : 1 + -(1 + b * v * a⁻¹) < 1 := by linarith
      have iu := Section03_03.one_sub_inv_lt_one qu
      have nu : 1 + -(1 + b * v * a⁻¹) ≠ 0 := fun h => m1 (by linarith)
      have ov := qv.trans one_pos
      have ow := qw.trans one_pos
      have oz := qz.trans one_pos
      simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, pl.dom, abs_defined_real, ln_defined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, qu, iu, nu, qu.ne', ov, ow, oz]
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := Section03_03.hasDerivAt_log_mul_log_div_primitive a0 b0 c0 d0 hD v0 A0 C0
        (Section03_03.hasPolylogarithmDerivatives_reflected qu nu) (Section03_03.hasPolylogarithmDerivatives_li (qv.trans one_pos) qv.ne) (Section03_03.hasPolylogarithmDerivatives_li (qw.trans one_pos) qw.ne) (Section03_03.hasPolylogarithmDerivatives_li (qz.trans one_pos) qz.ne)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes, evalWithPowers, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormOppositeConstantsAndSlopes, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

/-- RUBI 3.3 #41 over ℝ, where `a` and `c` are negative. -/
theorem rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument_holds_real : rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument.HoldsForAllExponentsWithHeads rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument.heads, Heads.polyLog], fun E hE env hcs t hF => by
    have K := PowerDerivativeLaws.realWithHeads E
    have pl := PolyLogDerivativeLaws.real (HeadInterpretation.Admits.of_single_head hE (by simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument.heads]))
    have hlt : ∀ x y, (FieldInterpretation.real.withHeadInterpretation E).lt x y ↔ x < y := fun _ _ => Iff.rfl
    have hln : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).ln x = Real.log x := fun _ => rfl
    have hld : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).lnDefined x ↔ 0 < x := fun _ => Iff.rfl
    have hap : ∀ x, 0 < (FieldInterpretation.real.withHeadInterpretation E).fn .abs x ↔ x ≠ 0 := fun _ => abs_pos
    have dn : (Expr.int (-1)).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? (-1) = some n ∧ (n < 0 → True) :=
      ⟨rfl, -1, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq (-1) (-1)).2 (by norm_num), fun _ => trivial⟩
    have d2 : ∀ x : ℝ, (((Expr.int 2).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 2 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 2) := fun x =>
      .inl ⟨rfl, 2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 2 2).2 (by norm_num), by norm_num⟩
    have d3 : ∀ x : ℝ, (((Expr.int 3).closed = true ∧ ∃ n, (FieldInterpretation.real.withHeadInterpretation E).toInt? 3 = some n ∧
        (n < 0 → ¬x = 0)) ∨ (PowerExtension.realWithHeads E).powDefined x 3) := fun x =>
      .inl ⟨rfl, 3, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq 3 3).2 (by norm_num), by norm_num⟩
    have hab : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).fn .abs x = |x| := fun _ => rfl
    have h3 : ∀ x, (PowerExtension.realWithHeads E).pow x 3 = x ^ 3 := fun x => by simpa using K.pow_int x 3
    simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hlt, hln, hld, -eventually_and, -mul_inv_rev, -mul_eq_zero] at hcs hF
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d at *
    obtain ⟨hD, ha, hc⟩ := hcs
    have hbd : 0 < b * d := by
      obtain ⟨⟨h1, h2⟩, -⟩ := hF.self_of_nhds
      have h4 : 0 < (b * t) * (d * t) := mul_pos (by linarith) (by linarith)
      have h5 : 0 < b * d * t ^ 2 := by linarith
      exact pos_of_mul_pos_left h5 (sq_nonneg t)
    have hac := mul_pos_of_neg_of_neg ha hc
    have a0 := ha.ne
    have c0 := hc.ne
    have b0 := left_ne_zero_of_mul hbd.ne'
    have d0 := right_ne_zero_of_mul hbd.ne'
    have facts : ∀ v, ((0 < a + b * v ∧ 0 < c + d * v) ∧ (¬v = 0 ∨ (PowerExtension.realWithHeads E).powDefined v (-1))) →
        v ≠ 0 ∧ a + b * v ≠ 0 ∧ c + d * v ≠ 0 ∧ 1 + b * v * a⁻¹ < 0 ∧ 1 + d * v * c⁻¹ < 0 ∧ 0 < d * (a + b * v) * (b * (c + d * v))⁻¹ ∧ 0 < c * (a + b * v) * (a * (c + d * v))⁻¹ ∧
        1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) ≠ 0 ∧ 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) ≠ 0 := by
      rintro v ⟨⟨hA, hC⟩, h0⟩
      have v0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one h0
      obtain ⟨e1, e2, e3, e4, e5, e6⟩ := Section03_03.polylogarithm_arguments_eq a0 b0 c0 hA hC
      rw [e1, e2, e3, e4]
      have p1 : 0 < (a + b * v) * (a ^ 2)⁻¹ := by positivity
      have p2 : 0 < (c + d * v) * (c ^ 2)⁻¹ := by positivity
      have p3 : 0 < (a + b * v) * (b ^ 2 * (c + d * v))⁻¹ := by positivity
      have p4 : 0 < (a + b * v) * (a ^ 2 * (c + d * v))⁻¹ := by positivity
      refine ⟨v0, hA.ne', hC.ne', mul_neg_of_neg_of_pos ha p1, mul_neg_of_neg_of_pos hc p2, mul_pos hbd p3, mul_pos hac p4, ?_, ?_⟩
      · rw [← e3, e5]
        exact mul_ne_zero hD (inv_ne_zero (mul_ne_zero b0 hC.ne'))
      · rw [← e4, e6]
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hD) v0) (inv_ne_zero (mul_ne_zero a0 hC.ne'))
    constructor
    · filter_upwards [hF] with v w
      obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts v w
      have hA := w.1.1
      have hC := w.1.2
      have m1 := mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0)
      have m2 := mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0)
      have m3 := mul_ne_zero b0 C0
      have m4 := mul_ne_zero a0 C0
      have m5 := mul_ne_zero c0 A0
      have m6 := mul_ne_zero m4 (inv_ne_zero m5)
      have m7 := mul_ne_zero hD (inv_ne_zero m3)
      have m8 := mul_ne_zero (mul_ne_zero hD v0) (inv_ne_zero m4)
      have ou := qu.trans one_pos
      have ov := qv.trans one_pos
      have ow : 1 + -(d * (a + b * v) * (b * (c + d * v))⁻¹) < 1 := by linarith
      have iw := Section03_03.one_sub_inv_lt_one qw
      have oz : 1 + -(c * (a + b * v) * (a * (c + d * v))⁻¹) < 1 := by linarith
      have iz := Section03_03.one_sub_inv_lt_one qz
      simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, pl.dom, abs_defined_real, ln_defined_abs_real,
        hld, hln, true_and, and_true, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, neg_eq_zero, Set.mem_ofPred_eq, intValue?]
      simp only [dn, d2, d3, hap, hA, hC, a0, b0, c0, A0, C0, m1, m2, m3, m4, m5, m6, m7, m8, ne_eq, not_false_eq_true,
        neg_eq_zero, two_ne_zero, show ((6 : ℝ) = 0) = False by norm_num, true_or, true_and, and_true, ou, ov, ow, qw, iw, nw, qw.ne', oz, qz, iz, nz, qz.ne']
    · obtain ⟨v0, A0, C0, qu, qv, qw, qz, nw, nz⟩ := facts t hF.self_of_nhds
      have nu : 1 + -(1 + b * t * a⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + b * t * a⁻¹) = -(b * t * a⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero b0 v0) (inv_ne_zero a0))
      have nv : 1 + -(1 + d * t * c⁻¹) ≠ 0 := by
        rw [show 1 + -(1 + d * t * c⁻¹) = -(d * t * c⁻¹) by ring]
        exact neg_ne_zero.2 (mul_ne_zero (mul_ne_zero d0 v0) (inv_ne_zero c0))
      have h := Section03_03.hasDerivAt_log_mul_log_div_primitive a0 b0 c0 d0 hD v0 A0 C0
        (Section03_03.hasPolylogarithmDerivatives_li (qu.trans one_pos) qu.ne) (Section03_03.hasPolylogarithmDerivatives_li (qv.trans one_pos) qv.ne) (Section03_03.hasPolylogarithmDerivatives_reflected qw nw) (Section03_03.hasPolylogarithmDerivatives_reflected qz nz)
      refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
      · simp [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument, evalWithPowers, K.pow_neg_one, hln, ea, eb, ec, ed]
      · simp only [rubi03_03Rule051TwoFactorsOfLogOfLinearOverXClosedFormRealFormNegativeArgument, evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, h3, pl.head, hab, Real.log_abs, hln,
          Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat, neg_mul, one_mul, ne_eq,
          String.reduceEq, not_false_eq_true, Function.update_of_ne, ea, eb, ec, ed]⟩

end OSR.Rubi
