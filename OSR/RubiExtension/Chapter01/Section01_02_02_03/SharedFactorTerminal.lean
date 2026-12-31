module

public import OSR.Toolkit.AppellF1
import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section

namespace OSR.RubiExtension.Trinomials.SharedFactor

open OSR.Toolkit

private theorem half_odd_ne_int {K : Type} [Field K] [CharZero K] (n k : ℤ) :
    (n : K) + 1/2 ≠ (k : K) := by
  intro h
  have h' : ((2*n + 1 - 2*k : ℤ) : K) = 0 := by push_cast; linear_combination 2*h
  have := Int.cast_eq_zero.1 h'
  omega

private theorem pullback_at_even_order {K : Type} [NontriviallyNormedField K] [CharZero K]
    (n : ℤ) {x A D : K} {F : K → K} (hx : x ≠ 0 ∨ 0 ≤ n)
    (hF : HasDerivAt F D (x^2))
    (hEq : x^2 * D + ((n : K) + 1/2) * F (x^2) = ((n : K) + 1/2) * A) :
    HasDerivAt (fun v => (v^(2*n+1 : ℤ) / (2*(n : K)+1)) * F (v^2)) (x^(2*n : ℤ)*A) x := by
  have hn : 2*(n : K)+1 ≠ 0 := by
    intro h
    exact half_odd_ne_int (K := K) n 0 (by push_cast; linear_combination h/2)
  have hpow : HasDerivAt (fun v : K => v^(2*n+1 : ℤ)) ((2*(n : K)+1)*x^(2*n : ℤ)) x := by
    have hp := hasDerivAt_zpow (2*n+1) x (hx.imp_right (by omega))
    simpa only [Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_ofNat, add_sub_cancel_right] using hp
  have hprod : x^(2*n+1 : ℤ) * x = x^(2*n : ℤ)*x^2 := by
    rcases eq_or_ne x 0 with rfl | h
    · simp
    · rw [zpow_add₀ h, zpow_one]
      ring
  refine ((hpow.div_const _).fun_mul (hF.comp (h := fun v : K => v^2) x (hasDerivAt_pow 2 x))).congr_deriv ?_
  simp only [Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  change ((2*(n : K)+1)*x^(2*n : ℤ)/(2*(n : K)+1))*F (x^2) +
    (x^(2*n+1 : ℤ)/(2*(n : K)+1))*(D*(2*x)) = _
  rw [mul_div_cancel_left₀ _ hn]
  rw [show x^(2*n+1 : ℤ)/(2*(n : K)+1)*(D*(2*x)) =
      x^(2*n : ℤ)*(x^2*D)*(2/(2*(n : K)+1)) by
    calc
      _ = x^(2*n+1 : ℤ)*x*(D*(2/(2*(n : K)+1))) := by ring
      _ = _ := by rw [hprod]; ring]
  field_simp [hn]
  linear_combination 2*(x^(2*n : ℤ))*hEq

/-- The existing real two-binomial Appell terminal accepts every even
integer weight on its centered chart, including the reciprocal weights
of the shared-factor exterior variants. -/
theorem released_even_terminal_real {p q b d x : ℝ} (n : ℤ) (hx : x ≠ 0 ∨ 0 ≤ n)
    (hU : b*x^2 < 1 ∨ IsNonpositiveInteger (-p))
    (hV : d*x^2 < 1 ∨ IsNonpositiveInteger (-q)) :
    HasDerivAt (fun v => v^(2*n+1 : ℤ)/(2*(n : ℝ)+1) *
      realAppellF1 ((n : ℝ)+1/2) (-p) (-q) (b*v^2) (d*v^2))
      (x^(2*n : ℤ)*((1-b*x^2)^p*(1-d*x^2)^q)) x := by
  have ha := Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (half_odd_ne_int (K := ℝ) n)
  obtain ⟨_, hF, hEq⟩ := realAppellF1_deriv ha hU hV
  simp only [neg_neg] at hEq
  exact pullback_at_even_order n hx hF hEq

/-- The same residual is closed on the principal complex chart, with
the complex Appell head and without a real-valued branch selector. -/
theorem released_even_terminal_complex {p q b d x : ℂ} (n : ℤ) (hx : x ≠ 0 ∨ 0 ≤ n)
    (hU : 1-b*x^2 ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-p))
    (hV : 1-d*x^2 ∈ Complex.slitPlane ∨ IsNonpositiveInteger (-q)) :
    HasDerivAt (fun v => v^(2*n+1 : ℤ)/(2*(n : ℂ)+1) *
      appellF1 ((n : ℂ)+1/2) (-p) (-q) (b*v^2) (d*v^2))
      (x^(2*n : ℤ)*((1-b*x^2)^p*(1-d*x^2)^q)) x := by
  have ha := Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast (half_odd_ne_int (K := ℂ) n)
  obtain ⟨_, hF, hEq⟩ := appellF1_deriv ha hU hV
  simp only [neg_neg] at hEq
  exact pullback_at_even_order n hx hF hEq

/-- All bounded shared-factor work orders, with either binomial as the
numerator, reach the released centered two-binomial terminal. -/
theorem bounded_work_real {a b x : ℝ} (p : ℝ) (ha : 0 < a) (h : |b| * x^2 < a) :
    HasDerivAt (fun v => (a^(2*p+1)) * (v *
      realAppellF1 (1/2) (-p-1) (-p) ((b/a)*v^2) ((-b/a)*v^2)))
      ((a-b*x^2)*(a^2-b^2*x^4)^p) x := by
  let U := 1 - (b/a)*x^2
  let V := 1 - (-b/a)*x^2
  have hU' : (b/a)*x^2 < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one ha]
    exact (mul_le_mul_of_nonneg_right (le_abs_self b) (sq_nonneg x)).trans_lt h
  have hV' : (-b/a)*x^2 < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one ha]
    exact (mul_le_mul_of_nonneg_right (neg_le_abs b) (sq_nonneg x)).trans_lt h
  have hU : 0 < U := sub_pos.mpr hU'
  have hV : 0 < V := sub_pos.mpr hV'
  have hA := released_even_terminal_real (x := x) (p := p+1) (q := p) 0 (Or.inr le_rfl)
    (Or.inl hU') (Or.inl hV')
  rw [show -(p+1) = -p-1 by ring] at hA
  have hA' : HasDerivAt (fun v => v * realAppellF1 (1/2) (-p-1) (-p)
      ((b/a)*v^2) ((-b/a)*v^2)) (U^(p+1)*V^p) x := by
    simpa only [U,V,Int.cast_zero, mul_zero, zero_add, zpow_one, div_one, zpow_zero, one_mul] using hA
  refine (hA'.const_mul (a^(2*p+1))).congr_deriv ?_
  have he : a - b*x^2 = a*U := by dsimp [U]; field_simp [ha.ne']
  have hQ : a^2 - b^2*x^4 = a^2*(U*V) := by dsimp [U,V]; field_simp [ha.ne']; ring
  rw [he,hQ,Real.mul_rpow (sq_nonneg a) (mul_nonneg hU.le hV.le),Real.mul_rpow hU.le hV.le,
    Real.rpow_add ha, Real.rpow_one, Real.rpow_add hU, Real.rpow_one,
    ← Real.rpow_natCast a 2, ← Real.rpow_mul ha.le]
  norm_num
  ring

/-- The exterior work orders use an even reciprocal weight. The two
choices of shared factor give opposite overall signs. -/
theorem exterior_work_real {b x : ℝ} (hb : 0 < b) (hx : 1 < b*x^2) (l : ℤ) (plus : Bool) :
    let p := (l : ℝ)-1/2
    let n := -2*l-1
    let δ : ℝ := if plus then -1/b else 1/b
    let sign : ℝ := if plus then 1 else -1
    HasDerivAt (fun v => -sign*b^(2*l : ℤ) *
        ((v⁻¹)^(2*n+1 : ℤ)/(2*(n : ℝ)+1) *
          realAppellF1 ((n : ℝ)+1/2) (-p-1) (-p) (δ*(v⁻¹)^2) (-δ*(v⁻¹)^2)))
      ((1+sign*b*x^2)*(-1+b^2*x^4)^p) x := by
  intro p n δ sign
  have hxn : x ≠ 0 := fun h => by norm_num [h] at hx
  let y := x⁻¹
  have hy : y ≠ 0 := inv_ne_zero hxn
  have hB : 0 < b*x^2 := zero_lt_one.trans hx
  have hL : y^2/b < 1 := by
    rw [div_lt_one hb]
    dsimp [y]
    rw [inv_pow, inv_lt_iff_one_lt_mul₀ (sq_pos_of_ne_zero hxn)]
    simpa only [mul_comm] using hx
  have hδ₁ : δ*y^2 < 1 := by
    cases plus <;> dsimp [δ] <;> rw [div_mul_eq_mul_div]
    · simpa only [one_mul] using hL
    · have hpos : 0 ≤ y^2/b := div_nonneg (sq_nonneg _) hb.le
      rw [neg_mul, one_mul, neg_div]
      linarith
  have hδ₂ : -δ*y^2 < 1 := by
    cases plus
    · change -(1/b)*y^2 < 1
      rw [neg_mul, div_mul_eq_mul_div, one_mul]
      linarith [div_nonneg (sq_nonneg y) hb.le]
    · change -(-1/b)*y^2 < 1
      rw [← neg_div, neg_neg, div_mul_eq_mul_div, one_mul]; exact hL
  let U := 1-δ*y^2
  let V := 1-(-δ)*y^2
  have hU : 0 < U := sub_pos.mpr hδ₁
  have hV : 0 < V := sub_pos.mpr hδ₂
  have hF := released_even_terminal_real (x := y) (p := p+1) (q := p) n (.inl hy) (.inl hδ₁) (.inl hδ₂)
  have hInv := hasDerivAt_inv hxn
  have hD := ((hF.comp (h := Inv.inv) x hInv).const_mul (-sign*b^(2*l : ℤ)))
  rw [show -(p+1) = -p-1 by ring] at hD
  refine hD.congr_deriv ?_
  have hUV : (b*x^2)^2*(U*V) = -1+b^2*x^4 := by
    cases plus <;> dsimp [U,V,δ,y] <;> field_simp [hb.ne',hxn] <;> ring
  have hsource : sign*(b*x^2)*U = 1+sign*b*x^2 := by
    cases plus <;> dsimp [U,sign,δ,y] <;> field_simp [hb.ne',hxn] <;> ring
  have hexp : 2*p+1 = ((2*l : ℤ) : ℝ) := by dsimp [p]; push_cast; ring
  have hpow : (b*x^2)*((b*x^2)^2)^p = b^(2*l : ℤ)*x^(4*l : ℤ) := by
    calc
      _ = (b*x^2)^(1+2*p) := by rw [Real.rpow_add hB, Real.rpow_one, Real.rpow_mul hB.le, Real.rpow_two]
      _ = _ := by
        rw [show 1+2*p = 2*p+1 by ring, hexp, Real.rpow_intCast, mul_zpow,
          ← zpow_ofNat, ← zpow_mul, show (2*(2*l):ℤ) = 4*l by ring]
  have hw : y^(2*n : ℤ)*((x^2)⁻¹) = x^(4*l : ℤ) := by
    dsimp only [y,n]
    rw [inv_zpow, ← zpow_neg, ← zpow_ofNat, ← zpow_neg, ← zpow_add₀ hxn]
    congr 1
    ring
  change (-sign*b^(2*l : ℤ))*((y^(2*n : ℤ)*(U^(p+1)*V^p))*(-(x^2)⁻¹)) = _
  rw [← hsource, ← hUV, Real.mul_rpow (sq_nonneg _) (mul_nonneg hU.le hV.le), Real.mul_rpow hU.le hV.le,
    Real.rpow_add hU, Real.rpow_one]
  calc
    _ = sign*b^(2*l : ℤ)*(y^(2*n : ℤ)*(x^2)⁻¹)*(U^p*U*V^p) := by ring
    _ = _ := by rw [hw, mul_assoc sign, ← hpow]; ring

end OSR.RubiExtension.Trinomials.SharedFactor
