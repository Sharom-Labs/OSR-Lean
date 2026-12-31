module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.HalfPower
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Signed weighted differentials for quartic quotients

Take `t = x²` without changing either source square root. The rational
weight is a function of `t`; the sheet depends on the signed original `x`.
The undivided identity is also valid at the regular original center.
-/

namespace OSR.RubiExtension.QuarticQuotients

open OSR FractionalPower Toolkit

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

noncomputable section

def linear (d e t : K) : K := d + e * t

def quadratic (a b c t : K) : K := a + b * t + c * t ^ 2

def weight (m : ℤ) (p : K → K) (t : K) : K := t ^ m * p t

def sheet (x r s : K) : K := x * r * s

omit [CharZero K] in
theorem square_sheet {x r s D T : K} (hr : r ^ 2 = D) (hs : s ^ 2 = T) :
    sheet x r s ^ 2 = x ^ 2 * D * T := by
  simp only [sheet, mul_pow, hr, hs]

private theorem cancel_half (L : InterpretationLaws I P) {v : K} (j : ℤ)
    (h : P.powDefined v (2⁻¹ + ((j - 1 : ℤ) : K))) :
    P.pow v (2⁻¹ + ((j - 1 : ℤ) : K)) * I.root v 2 = v ^ j := by
  have hv := L.pow.ne_zero _ _ h
  have hdef : P.powDefined v (2⁻¹ : K) := (L.powDefined_add_int_iff (j - 1)).mp h
  calc
    _ = I.root v 2 * v ^ (j - 1) * I.root v 2 := by
      rw [L.pow_add_int hv, L.pow_half v hv]
    _ = v ^ (j - 1) * (P.pow v (2⁻¹ : K)) ^ 2 := by rw [L.pow_half v hv]; ring
    _ = v ^ (j - 1) * v := by
      have hsq := L.half_sq (n := 1) (by simpa only [one_mul] using hdef)
      rw [one_mul] at hsq
      rw [← hsq]
      have hp := L.pow.pow_int v 1
      rw [Int.cast_one, zpow_one] at hp
      rw [hp]
    _ = v ^ (j - 1) * v ^ (1 : ℤ) := by rw [zpow_one]
    _ = v ^ j := by rw [← zpow_add₀ hv, sub_add_cancel]

/-- A half-integral pair becomes a rational weight over the two original roots.
`p` is any polynomial weight (the handoff is pointwise and needs no degree cap). -/
theorem weighted_elliptic (L : InterpretationLaws I P) (x D T : K)
    (p : K → K) (m j k : ℤ)
    (hD : P.powDefined D (2⁻¹ + ((j - 1 : ℤ) : K)))
    (hT : P.powDefined T (2⁻¹ + ((k - 1 : ℤ) : K))) :
    (x ^ (2 * m)) * p (x ^ 2) * P.pow D (2⁻¹ + ((j - 1 : ℤ) : K)) *
      P.pow T (2⁻¹ + ((k - 1 : ℤ) : K)) * (I.root D 2 * I.root T 2) =
    weight m p (x ^ 2) * D ^ j * T ^ k := by
  calc
    _ = weight m p (x ^ 2) *
        (P.pow D (2⁻¹ + ((j - 1 : ℤ) : K)) * I.root D 2) *
        (P.pow T (2⁻¹ + ((k - 1 : ℤ) : K)) * I.root T 2) := by
      rw [show x ^ 2 = x ^ (2 : ℤ) by simp, zpow_mul]; unfold weight; ring
    _ = _ := by rw [cancel_half L j hD, cancel_half L k hT]

/-- For an integral quartic denominator only the linear factor supplies a root. -/
theorem weighted_conic (L : InterpretationLaws I P) (x D T : K)
    (p : K → K) (m j : ℤ) (hD : P.powDefined D (2⁻¹ + ((j - 1 : ℤ) : K))) :
    (x ^ (2 * m)) * p (x ^ 2) * P.pow D (2⁻¹ + ((j - 1 : ℤ) : K)) / T ^ 2 * I.root D 2 =
      weight m p (x ^ 2) * D ^ j / T ^ 2 := by
  calc
    _ = weight m p (x ^ 2) *
        (P.pow D (2⁻¹ + ((j - 1 : ℤ) : K)) * I.root D 2) / T ^ 2 := by
      rw [show x ^ 2 = x ^ (2 : ℤ) by simp, zpow_mul]; unfold weight; ring
    _ = _ := by rw [cancel_half L j hD]

/-- Signed parameter for the conic, regular at the original center. -/
def conicParameter (r : K → K) (x : K) : K := x / r x

omit [CharZero K] in
/-- Rational inverse in the squared variable; it does not require `x ≠ 0`. -/
theorem conic_parameter_sq {d e x r : K} (hd : d ≠ 0) (hr : r ≠ 0)
    (hrsq : r ^ 2 = linear d e (x ^ 2)) :
    1 - e * (x / r) ^ 2 = d / r ^ 2 ∧
    d * (x / r) ^ 2 / (1 - e * (x / r) ^ 2) = x ^ 2 := by
  have h : 1 - e * (x / r) ^ 2 = d / r ^ 2 := by
    field_simp
    rw [hrsq]
    unfold linear
    ring
  refine ⟨h, ?_⟩
  rw [h]
  field_simp

omit [CharZero K] in
/-- Composing a rational conic primitive through the unsigned variable `t`
would lose the derivative at `x = 0`. The signed parameter does not. -/
theorem pullback_conic_center {F r : K → K} {d e x W : K}
    (hd : d ≠ 0) (hr : r x ≠ 0) (hrsq : r x ^ 2 = linear d e (x ^ 2))
    (hroot : HasDerivAt r (e * x / r x) x)
    (hF : HasDerivAt F (W / (1 - e * conicParameter r x ^ 2)) (conicParameter r x)) :
    HasDerivAt (fun z => F (conicParameter r z)) (W / r x) x := by
  have h := (hasDerivAt_id x).div hroot hr
  have hvalue : W / (1 - e * conicParameter r x ^ 2) *
      ((1 * r x - id x * (e * x / r x)) / r x ^ 2) = W / r x := by
    rw [conicParameter, (conic_parameter_sq hd hr hrsq).1, id, one_mul]
    field_simp
    rw [hrsq, linear]
    ring
  convert hF.comp x h using 1
  · rfl
  · exact hvalue.symm

/-- A primitive in the nonstationary quadratic coordinate pulls back on the
chosen sheet; the denominator is never silently given a principal sign. -/
theorem pullback_square {F : K → K} {x r s W : K} (hx : x ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hF : HasDerivAt F (W / (2 * sheet x r s)) (x ^ 2)) :
    HasDerivAt (fun z => F (z ^ 2)) (W / (r * s)) x := by
  have ht : HasDerivAt (fun z : K => z ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
    · funext z; exact pow_two z
    · simp only [id, one_mul, mul_one, two_mul]
  have hvalue : W / (2 * sheet x r s) * (2 * x) = W / (r * s) := by
    unfold sheet
    field_simp
  convert hF.comp x ht using 1
  · rfl
  · exact hvalue.symm

/-- The reciprocal cubic, in the scaling `u = 1/D`, `Y = u² y`. -/
def cubic (a b c d e u : K) : K :=
  (1 - d * u) * (a * e ^ 2 * u ^ 2 + b * e * u * (1 - d * u) + c * (1 - d * u) ^ 2) / e ^ 3

omit [CharZero K] in
theorem inverse_linear {d e t : K} (he : e ≠ 0) (hD : linear d e t ≠ 0) :
    (1 - d * (linear d e t)⁻¹) / (e * (linear d e t)⁻¹) = t := by
  field_simp
  simp only [linear]
  ring

omit [CharZero K] in
theorem square_reciprocal_sheet {a b c d e x r s : K}
    (he : e ≠ 0) (hD : linear d e (x ^ 2) ≠ 0)
    (hr : r ^ 2 = linear d e (x ^ 2)) (hs : s ^ 2 = quadratic a b c (x ^ 2)) :
    let u := (linear d e (x ^ 2))⁻¹
    (u ^ 2 * sheet x r s) ^ 2 = cubic a b c d e u := by
  dsimp only
  rw [mul_pow, square_sheet hr hs]
  have h : 1 - d * (linear d e (x ^ 2))⁻¹ = e * (linear d e (x ^ 2))⁻¹ * x ^ 2 := by
    field_simp
    simp only [linear]
    ring
  unfold cubic quadratic
  rw [h]
  field_simp

/-- The reciprocal substitution still has the same signed differential. -/
theorem pullback_reciprocal {F : K → K} {d e x r s W : K}
    (he : e ≠ 0) (hx : x ≠ 0) (hr : r ≠ 0) (hs : s ≠ 0)
    (hD : linear d e (x ^ 2) ≠ 0)
    (hF : HasDerivAt F (-W / (2 * e * ((linear d e (x ^ 2))⁻¹ ^ 2 * sheet x r s)))
      (linear d e (x ^ 2))⁻¹) :
    HasDerivAt (fun z => F (linear d e (z ^ 2))⁻¹) (W / (r * s)) x := by
  have ht : HasDerivAt (fun z : K => z ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
    · funext z; exact pow_two z
    · simp only [id, one_mul, mul_one, two_mul]
  have hu : HasDerivAt (fun z => (linear d e (z ^ 2))⁻¹)
      (-(e * (2 * x)) / linear d e (x ^ 2) ^ 2) x :=
    (((ht.const_mul e).const_add d).inv hD)
  have hvalue : (-W / (2 * e * ((linear d e (x ^ 2))⁻¹ ^ 2 * sheet x r s))) *
      (-(e * (2 * x)) / linear d e (x ^ 2) ^ 2) = W / (r * s) := by
    unfold sheet
    field_simp
  convert hF.comp x hu using 1
  · rfl
  · exact hvalue.symm


/-- End-to-end composition of any valid reciprocal cubic terminal with the
original half-integral factors, in either field interpretation. -/
theorem elliptic_terminal_pullback (L : InterpretationLaws I P) {F : K → K}
    {a b c d e x : K} (w : K → K) (m j k : ℤ) (he : e ≠ 0) (hx : x ≠ 0)
    (hD : I.rootDefined (linear d e (x ^ 2)) 2)
    (hT : I.rootDefined (quadratic a b c (x ^ 2)) 2)
    (hDp : P.powDefined (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)))
    (hTp : P.powDefined (quadratic a b c (x ^ 2)) (2⁻¹ + ((k - 1 : ℤ) : K)))
    (hF : let D := linear d e (x ^ 2)
          let T := quadratic a b c (x ^ 2)
          let Y := D⁻¹ ^ 2 * sheet x (I.root D 2) (I.root T 2)
          HasDerivAt F (-(weight m w (x ^ 2) * D ^ j * T ^ k) / (2 * e * Y)) D⁻¹) :
    HasDerivAt (fun z => F (linear d e (z ^ 2))⁻¹)
      (x ^ (2 * m) * w (x ^ 2) * P.pow (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)) *
        P.pow (quadratic a b c (x ^ 2)) (2⁻¹ + ((k - 1 : ℤ) : K))) x := by
  have hd := L.pow.ne_zero _ _ hDp
  have ht := L.pow.ne_zero _ _ hTp
  have dr := L.root_ne_zero hD hd
  have tr := L.root_ne_zero hT ht
  refine (pullback_reciprocal he hx dr tr hd hF).congr_deriv ?_
  exact ((eq_div_iff (mul_ne_zero dr tr)).mpr (weighted_elliptic L x _ _ w m j k hDp hTp)).symm


private theorem linear_root_derivative (L : InterpretationLaws I P) {d e x : K}
    (h : I.rootDefined (linear d e (x ^ 2)) 2) (h0 : linear d e (x ^ 2) ≠ 0) :
    HasDerivAt (fun z => I.root (linear d e (z ^ 2)) 2) (e * x / I.root (linear d e (x ^ 2)) 2) x := by
  have ht : HasDerivAt (fun z : K => z ^ 2) (2 * x) x := by
    convert (hasDerivAt_id x).mul (hasDerivAt_id x) using 1
    · funext z; exact pow_two z
    · simp only [id, one_mul, mul_one, two_mul]
  have hlin : HasDerivAt (fun z => linear d e (z ^ 2)) (e * (2 * x)) x :=
    (ht.const_mul e).const_add d
  refine (L.hasDerivAt_root_comp hlin h h0).1.congr_deriv ?_
  have hr := L.root_ne_zero h h0
  have hs := L.root_sq _ h
  field_simp
  rw [hs]

/-- A cubic terminal expressed in the signed local parameter at its branch
root pulls back also at `x = 0`. This form never divides by the cubic sheet. -/
theorem elliptic_center_terminal_pullback (L : InterpretationLaws I P) {F : K → K}
    {a b c d e x : K} (w : K → K) (m j k : ℤ) (hd : d ≠ 0)
    (_hx : x ≠ 0 ∨ 0 ≤ m)
    (hD : I.rootDefined (linear d e (x ^ 2)) 2)
    (hT : I.rootDefined (quadratic a b c (x ^ 2)) 2)
    (hDp : P.powDefined (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)))
    (hTp : P.powDefined (quadratic a b c (x ^ 2)) (2⁻¹ + ((k - 1 : ℤ) : K)))
    (hF : let D := linear d e (x ^ 2)
          let T := quadratic a b c (x ^ 2)
          let z := conicParameter (fun v => I.root (linear d e (v ^ 2)) 2) x
          HasDerivAt F (weight m w (x ^ 2) * D ^ j * T ^ k /
            I.root T 2 / (1 - e * z ^ 2)) z) :
    HasDerivAt (fun z => F (conicParameter (fun v => I.root (linear d e (v ^ 2)) 2) z))
      (x ^ (2 * m) * w (x ^ 2) * P.pow (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)) *
        P.pow (quadratic a b c (x ^ 2)) (2⁻¹ + ((k - 1 : ℤ) : K))) x := by
  have h0 := L.pow.ne_zero _ _ hDp
  have dr := L.root_ne_zero hD h0
  have hroot := linear_root_derivative L hD h0
  have tr := L.root_ne_zero hT (L.pow.ne_zero _ _ hTp)
  refine (pullback_conic_center (r := fun z => I.root (linear d e (z ^ 2)) 2) hd dr (L.root_sq _ hD) hroot hF).congr_deriv ?_
  rw [div_div, mul_comm (I.root (quadratic a b c (x ^ 2)) 2)]
  exact ((eq_div_iff (mul_ne_zero dr tr)).mpr (weighted_elliptic L x _ _ w m j k hDp hTp)).symm

/-- End-to-end transfer from a rational conic primitive, including the
signed center. The quartic factor has integral order and no root here. -/
theorem conic_terminal_pullback (L : InterpretationLaws I P) {F : K → K}
    {a b c d e x : K} (w : K → K) (m j : ℤ) (hd : d ≠ 0)
    (_hx : x ≠ 0 ∨ 0 ≤ m) (_hT : quadratic a b c (x ^ 2) ≠ 0)
    (hD : I.rootDefined (linear d e (x ^ 2)) 2)
    (hDp : P.powDefined (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)))
    (hF : let D := linear d e (x ^ 2)
          let T := quadratic a b c (x ^ 2)
          let z := conicParameter (fun v => I.root (linear d e (v ^ 2)) 2) x
          HasDerivAt F (weight m w (x ^ 2) * D ^ j / T ^ 2 / (1 - e * z ^ 2)) z) :
    HasDerivAt (fun z => F (conicParameter (fun v => I.root (linear d e (v ^ 2)) 2) z))
      (x ^ (2 * m) * w (x ^ 2) * P.pow (linear d e (x ^ 2)) (2⁻¹ + ((j - 1 : ℤ) : K)) /
        quadratic a b c (x ^ 2) ^ 2) x := by
  have h0 := L.pow.ne_zero _ _ hDp
  have dr := L.root_ne_zero hD h0
  have hroot := linear_root_derivative L hD h0
  refine (pullback_conic_center (r := fun z => I.root (linear d e (z ^ 2)) 2) hd dr (L.root_sq _ hD) hroot hF).congr_deriv ?_
  exact ((eq_div_iff dr).mpr (weighted_conic L x _ _ w m j hDp)).symm

end
end OSR.RubiExtension.QuarticQuotients
