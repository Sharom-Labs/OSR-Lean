module

public import OSR.Toolkit.AppellF1Calc

@[expose] public section

/-! The cotangent Appell primitive has the same derivative calculation over either field;
its real and complex domain checks supply the separate power and cut hypotheses. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Differentiate the written cotangent Appell primitive using only the two powers
used by the calculation. A terminating first Appell order also permits its cut. -/
theorem hasDerivAt_cotangent_appell_on_written_domain {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop} {e c d m a b n t : 𝕜}
    (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (C : TrigAndExpLaws I)
    (h2 : I.lt 0 2) (hab : a^2 + -b^2 = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (e0 : e ≠ 0) (d0 : d ≠ 0)
    (hB : ¬IsNonpositiveInteger ((m+1)*2⁻¹)) (s0 : I.sin (c+d*t) ≠ 0)
    (p1 : P.powDefined (e * (I.cos (c+d*t) * (I.sin (c+d*t))⁻¹)) m)
    (p2 : P.powDefined (a + b*(I.sin (c+d*t))⁻¹) n)
    (r1 : ∀ q, P.powDefined 2 q)
    (rpos : P.powDefined (a * (a + b * (I.sin (c+d*t))⁻¹)⁻¹) (m+n+1))
    (rneg : P.powDefined (a * (a + b * (I.sin (c+d*t))⁻¹)⁻¹) (-(m+n)))
    (rprod : P.powDefined (2 * (a * (a + b * (I.sin (c+d*t))⁻¹)⁻¹)) (-(m+n)))
    (r2 : Off ((b*(I.sin (c+d*t))⁻¹ + -a) * (a + b*(I.sin (c+d*t))⁻¹)⁻¹) ∨ IsNonpositiveInteger (m+n))
    (r3 : Off ((a + -(b*(I.sin (c+d*t))⁻¹)) * (a + b*(I.sin (c+d*t))⁻¹)⁻¹)) :
    let S := fun v => (I.sin (c+d*v))⁻¹
    let X := fun v => a+b*S v
    let Y := fun v => e*(I.cos (c+d*v)*S v)
    HasDerivAt (fun v => -(P.pow 2 (m+n+1) * P.pow (Y v) (m+1) * P.pow (X v) n *
      ((m+1)⁻¹*(e⁻¹*d⁻¹)) * P.pow (a*(X v)⁻¹) (m+n+1) *
        F ((m+1)*2⁻¹) (m+n) 1 ((b*S v + -a)*(X v)⁻¹) ((a + -(b*S v))*(X v)⁻¹)))
      (P.pow (Y t) m * P.pow (X t) n) t := by
  dsimp only
  have hm : m + 1 ≠ 0 := fun h => hB ⟨0, by rw [h]; simp⟩
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have u0 := K.ne_zero _ _ p1
  have c0 : I.cos (c + d * t) ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul u0)
  have X0 := K.ne_zero _ _ p2
  have hl : HasDerivAt (fun v => c + d * v) d t := by
    simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have ds : HasDerivAt (fun v => I.sin (c + d * v)) (I.cos (c + d * t) * d) t := (C.sin _).comp t hl
  have dc : HasDerivAt (fun v => I.cos (c + d * v)) (-I.sin (c + d * t) * d) t := (C.cos _).comp t hl
  have hsc := C.sq (c + d * t)
  have dX := ((ds.fun_inv s0).const_mul b).const_add a
  have d1 := K.hasDerivAt_comp_div (f := fun v => e * (I.cos (c + d * v) * (I.sin (c + d * v))⁻¹))
    (p := m + 1) (K.defined_add_one p1) ((dc.fun_mul (ds.fun_inv s0)).const_mul e)
  have d2 := K.hasDerivAt_comp_div (f := fun v => a + b * (I.sin (c + d * v))⁻¹) (p := n) p2 dX
  have d3 := K.hasDerivAt_comp_div (f := fun v => a * (a + b * (I.sin (c + d * v))⁻¹)⁻¹)
    (p := m + n + 1) rpos ((dX.fun_inv X0).const_mul a)
  have dw := ((((ds.fun_inv s0).const_mul b).fun_neg).const_add a).fun_mul (dX.fun_inv X0)
  have k1 : ∀ v, (b * (I.sin (c + d * v))⁻¹ + -a) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹ =
      -1 * ((a + -(b * (I.sin (c + d * v))⁻¹)) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹) := fun v => by ring
  have k2 : ∀ v, (a + -(b * (I.sin (c + d * v))⁻¹)) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹ =
      1 * ((a + -(b * (I.sin (c + d * v))⁻¹)) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹) := fun v => by ring
  have h := (H.hasDerivAt_mul_left (a := (m + 1) * 2⁻¹) (b₁ := m + n) (b₂ := 1) (k₁ := -1) (k₂ := 1)
    (w := fun v => (a + -(b * (I.sin (c + d * v))⁻¹)) * (a + b * (I.sin (c + d * v))⁻¹)⁻¹)
    (y := fun v => P.pow (e * (I.cos (c + d * v) * (I.sin (c + d * v))⁻¹)) (m + 1) *
      P.pow (a + b * (I.sin (c + d * v))⁻¹) n *
      P.pow (a * (a + b * (I.sin (c + d * v))⁻¹)⁻¹) (m + n + 1))
    (σ := -(2 * b * d * (a * I.cos (c + d * t))⁻¹) *
      (P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) *
      P.pow (a + b * (I.sin (c + d * t))⁻¹) n *
      P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (m + n + 1))) hB
    (by rw [← k1]; exact r2) (.inl (by rw [← k2]; exact r3))
    (((d1.fun_mul d2).fun_mul d3).congr_deriv ?_) dw ?_).const_mul
      (-(P.pow 2 (m + n + 1) * ((m + 1)⁻¹ * (e⁻¹ * d⁻¹))))
  · refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
    · have e1 : 1 - -1 * ((a + -(b * (I.sin (c + d * t))⁻¹)) * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) =
          2 * (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) := by
        have := mul_inv_cancel₀ X0
        linear_combination -this
      have e2 : 1 - 1 * ((a + -(b * (I.sin (c + d * t))⁻¹)) * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) =
          2 * (b * (I.sin (c + d * t))⁻¹) * (a + b * (I.sin (c + d * t))⁻¹)⁻¹ := by
        have := mul_inv_cancel₀ X0
        linear_combination -this
      rw [e1, e2, K.pow_neg_one, K.pow_add_one m u0]
      have e3 := (A.mul_base 2 (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (-(m + n)) (.inr h2)
        rprod rneg).2
      have e4 : ∀ u, u ≠ 0 → P.powDefined u (-(m+n)) → P.powDefined u (m+n+1) → P.pow u (-(m + n)) * P.pow u (m + n + 1) = u :=
        fun u hu h₁ h₂ => by
          rw [← (A.add u _ _ h₁ h₂).2, show -(m + n) + (m + n + 1) = ((1 : ℤ) : 𝕜) by push_cast; ring,
            K.pow_int, zpow_one]
      have e5 := e4 2 h20 (r1 _) (r1 _)
      have e6 := e4 _ (mul_ne_zero a0 (inv_ne_zero X0)) rneg rpos
      rw [e3]
      generalize P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (-(m + n)) = U at *
      generalize P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (m + n + 1) = V at *
      generalize P.pow 2 (-(m + n)) = p at *
      generalize P.pow 2 (m + n + 1) = q at *
      generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = Y at *
      generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) m = Z at *
      generalize a + b * (I.sin (c + d * t))⁻¹ = X at *
      generalize I.sin (c + d * t) = s at *
      generalize I.cos (c + d * t) = k at *
      trans (p * q) * (U * V) * (Z * Y) * (2 * a)⁻¹ * X
      · field_simp
      · rw [e5, e6]
        field_simp
    · simp only [← k1, one_mul]
      ring
  · generalize P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (m + n + 1) = V at *
    generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = Y at *
    generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) = Z at *
    have X1 : I.sin (c + d * t) * a + b ≠ 0 := fun h => X0 (by field_simp; linear_combination h)
    generalize I.sin (c + d * t) = s at *
    generalize I.cos (c + d * t) = k at *
    field_simp
    linear_combination Z * Y * V * (m + 1) * (-(a ^ 2 * s) * hsc - s * hab)
  · generalize P.pow (a * (a + b * (I.sin (c + d * t))⁻¹)⁻¹) (m + n + 1) = V at *
    generalize P.pow (a + b * (I.sin (c + d * t))⁻¹) n = Y at *
    generalize P.pow (e * (I.cos (c + d * t) * (I.sin (c + d * t))⁻¹)) (m + 1) = Z at *
    have X1 : I.sin (c + d * t) * a + b ≠ 0 := fun h => X0 (by field_simp; linear_combination h)
    generalize I.sin (c + d * t) = s at *
    generalize I.cos (c + d * t) = k at *
    field_simp
    linear_combination Z * Y * V * 2 * s * (a ^ 2 * hsc + hab)

/-- Differentiate the Appell primitive of `(e cot u)^m (a + b csc u)^n` when `a² = b²`. -/
theorem hasDerivAt_cotangent_appell {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop} {e c d m a b n t : 𝕜}
    (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : AppellF1DerivativeLaws I P F Off) (C : TrigAndExpLaws I)
    (h2 : I.lt 0 2) (hab : a^2 + -b^2 = 0) (a0 : a ≠ 0) (b0 : b ≠ 0) (e0 : e ≠ 0) (d0 : d ≠ 0)
    (hB : ¬IsNonpositiveInteger ((m+1)*2⁻¹)) (s0 : I.sin (c+d*t) ≠ 0)
    (p1 : P.powDefined (e * (I.cos (c+d*t) * (I.sin (c+d*t))⁻¹)) m)
    (p2 : P.powDefined (a + b*(I.sin (c+d*t))⁻¹) n)
    (r1 : ∀ q, P.powDefined 2 q ∧ P.powDefined (a * (a + b*(I.sin (c+d*t))⁻¹)⁻¹) q ∧
      P.powDefined (2 * (a * (a + b*(I.sin (c+d*t))⁻¹)⁻¹)) q)
    (r2 : Off ((b*(I.sin (c+d*t))⁻¹ + -a) * (a + b*(I.sin (c+d*t))⁻¹)⁻¹))
    (r3 : Off ((a + -(b*(I.sin (c+d*t))⁻¹)) * (a + b*(I.sin (c+d*t))⁻¹)⁻¹)) :
    let S := fun v => (I.sin (c+d*v))⁻¹
    let X := fun v => a+b*S v
    let Y := fun v => e*(I.cos (c+d*v)*S v)
    HasDerivAt (fun v => -(P.pow 2 (m+n+1) * P.pow (Y v) (m+1) * P.pow (X v) n *
      ((m+1)⁻¹*(e⁻¹*d⁻¹)) * P.pow (a*(X v)⁻¹) (m+n+1) *
        F ((m+1)*2⁻¹) (m+n) 1 ((b*S v + -a)*(X v)⁻¹) ((a + -(b*S v))*(X v)⁻¹)))
      (P.pow (Y t) m * P.pow (X t) n) t :=
  hasDerivAt_cotangent_appell_on_written_domain K A H C h2 hab a0 b0 e0 d0 hB s0 p1 p2
    (fun q => (r1 q).1) (r1 _).2.1 (r1 _).2.1 (r1 _).2.2 (.inl r2) r3

end OSR.Toolkit
