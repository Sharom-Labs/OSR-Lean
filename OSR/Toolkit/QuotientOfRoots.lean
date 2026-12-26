module

public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.QuotientByRootForEveryExponent

/-!
# The substitution `y = x^(n/k)/(a + b x^n)^(1/k)` for every exponent `n`

With `s = p + (m + 1)/n` and `k = Denominator[p]`, RUBI writes `∫ x^m (a + b x^n)^p dx = (k a^s/n) ∫ y^(k (m + 1)/n - 1) (1 - b y^k)^(-s - 1) dy`.

* `IsQuotientOfRootsAt`: what `y` needs at a point. `isQuotientOfRootsAt_real`: over ℝ it has that for `x > 0`, `a + b x^n > 0` and `a > 0`.
  `isQuotientOfRootsAt_complex`: over ℂ it has that for `a > 0`, a real `b` and a real `n` from -1 to 1, where `x` and `a + b x^n` are off the cut;
* `abs_arg_binomial_sub_arg_binomial_lt_pi`: the reason for that, the arguments of two real binomials in `x^n` differ by less than `π`;
* `mul_binomials_complex` and `isQuotientOfRootsAt_complex_of_product`: the same for two binomials with `a₂ b₁ + a₁ b₂ = 0`;
* `branchCutsAreThin_binomial`: the cut of `a + b x^n` is thin;
* `hasStrictDerivAt_quotient_of_roots`: the derivative of `y`, for one binomial and for a product of two;
* `InterpretationLaws.quotient_of_roots_integrand` and `InterpretationLaws.quotient_of_roots_integrand_with_factor`: the integrands agree, without and with a
  factor `(c + d x^n)^q`;
* `powDefined_mul_real_of_pos` and `powDefined_mul_complex_of_binomials`: when `(a/(a + b x^n) (c + d x^n))^q` splits;
* `withFunctionsEqualOne`: function symbols with the value 1, for the refutation of a rule with heads.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- What `y = v^(N/κ)/W^(1/κ)` needs at `x = v`: its powers with the exponents `κ` and `κ (m + 1)/N - 1` split, and `(A/W)^s W^s = A^s`. -/
structure IsQuotientOfRootsAt (P : PowerExtension I) (A W N κ m s v y : 𝕜) : Prop where
  pow_κ : P.powDefined y κ ∧ P.pow y κ = P.pow v N * W⁻¹
  pow_e : P.powDefined y (κ * ((m + 1) * N⁻¹) + -1) ∧ P.pow y (κ * ((m + 1) * N⁻¹) + -1) * y = P.pow v m * v * (P.pow W ((m + 1) * N⁻¹))⁻¹
  root_e : P.powDefined W ((m + 1) * N⁻¹)
  ratio : P.powDefined (A * W⁻¹) s
  coeff : P.powDefined A s
  shifted : P.powDefined W s
  split : P.pow (A * W⁻¹) s * P.pow W s = P.pow A s

/-- `y' = (N/κ) A y/(x W)` for `y = Z/R`, where `Z' = (N/κ) Z/x`, `R' = R W'/(κ W)` and `W = A + B X`, `X' = N X/x`. -/
theorem hasStrictDerivAt_quotient_of_roots {Z R : 𝕜 → 𝕜} {A B X W N κ v : 𝕜} (v0 : v ≠ 0) (W0 : W ≠ 0) (R0 : R v ≠ 0) (hW : W = A + B * X)
    (hZ : HasStrictDerivAt Z (N * κ⁻¹ * Z v * v⁻¹) v) (hR : HasStrictDerivAt R (κ⁻¹ * R v * (B * (N * X * v⁻¹)) * W⁻¹) v) :
    HasStrictDerivAt (fun x => Z x * (R x)⁻¹) (N * κ⁻¹ * A * (Z v * (R v)⁻¹) * v⁻¹ * W⁻¹) v := by
  refine (hZ.fun_mul ((hasStrictDerivAt_inv R0).comp v hR)).congr_deriv ?_
  simp only [Function.comp]
  have e : A = W - B * X := by rw [hW]; ring
  rw [e]
  generalize Z v = z
  generalize R v = r at R0 ⊢
  generalize κ⁻¹ = l
  field_simp
  ring

/-- `Z' = (N/κ) Z/x` for `Z = x^(N/κ)`. -/
theorem InterpretationLaws.hasStrictDerivAt_root_of_power (L : InterpretationLaws I P) {N κ v : 𝕜} (h : P.powDefined v (N * κ⁻¹)) :
    HasStrictDerivAt (fun x => P.pow x (N * κ⁻¹)) (N * κ⁻¹ * P.pow v (N * κ⁻¹) * v⁻¹) v :=
  (hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h).congr_deriv (by simp only [id]; ring)

/-- `R' = R w'/(κ w)` for `R = w^(1/κ)`, `w = a + b x^n`. -/
theorem InterpretationLaws.hasStrictDerivAt_root_of_binomial (L : InterpretationLaws I P) {a b n κ v : 𝕜} (h1 : P.powDefined v n) (h2 : P.powDefined (a + b * P.pow v n) κ⁻¹) :
    HasStrictDerivAt (fun x => P.pow (a + b * P.pow x n) κ⁻¹) (κ⁻¹ * P.pow (a + b * P.pow v n) κ⁻¹ * (b * (n * P.pow v n * v⁻¹)) * (a + b * P.pow v n)⁻¹) v := by
  have hx := hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h1
  exact (hasStrictDerivAt_powerExtension_comp L.pow ((hx.const_mul b).const_add a) h2).congr_deriv (by simp only [id]; ring)

/-- `1 - B y^κ = A/W` where `y^κ = X/W` and `W = A + B X`. -/
theorem one_sub_mul_quotient {A B X W : 𝕜} (W0 : W ≠ 0) (hW : W = A + B * X) : 1 + -1 * B * (X * W⁻¹) = A * W⁻¹ := by
  have e : A = W - B * X := by rw [hW]; ring
  rw [e]; field_simp; ring

/-- The integrands agree: `v^m W^p = (κ A^s/N) y^(κ (m + 1)/N - 1) (1 - B y^κ)^(-s - 1) y'` for `s = p + (m + 1)/N`. -/
theorem InterpretationLaws.quotient_of_roots_integrand (L : InterpretationLaws I P) {A B W N κ m p s v y : 𝕜} (hs : s = p + (m + 1) * N⁻¹) (κ0 : κ ≠ 0) (N0 : N ≠ 0)
    (v0 : v ≠ 0) (hW : W = A + B * P.pow v N) (hp : P.powDefined W p) (h : IsQuotientOfRootsAt P A W N κ m s v y) :
    P.powDefined (1 + -1 * B * P.pow y κ) (s + 1) ∧ P.pow (1 + -1 * B * P.pow y κ) (s + 1) ≠ 0 ∧
      P.pow v m * P.pow W p = κ * P.pow A s * N⁻¹ * (P.pow y (κ * ((m + 1) * N⁻¹) + -1) * (P.pow (1 + -1 * B * P.pow y κ) (s + 1))⁻¹ * (N * κ⁻¹ * A * y * v⁻¹ * W⁻¹)) := by
  obtain ⟨⟨-, h3⟩, ⟨-, h4⟩, h2, h5, h6, h7, h8⟩ := h
  have A0 := L.pow.ne_zero _ _ h6
  have W0 := L.pow.ne_zero _ _ hp
  have q0 : A * W⁻¹ ≠ 0 := mul_ne_zero A0 (inv_ne_zero W0)
  have h9 : P.powDefined (A * W⁻¹) (s + 1) := L.pow.defined_of_eq_add_int 1 h5 (by push_cast; ring)
  have h10 : P.pow (A * W⁻¹) (s + 1) = P.pow (A * W⁻¹) s * (A * W⁻¹) := by
    rw [L.pow.pow_eq_pow_mul_zpow (p := s) 1 q0 (by push_cast; ring), zpow_one]
  have h11 : P.pow W s = P.pow W p * P.pow W ((m + 1) * N⁻¹) := by rw [← (L.alg.add _ _ _ hp h2).2, hs]
  rw [h3, one_sub_mul_quotient W0 hW]
  refine ⟨h9, L.alg.ne_zero _ _ h9, ?_⟩
  rw [h10, ← h8, h11]
  have k2 := L.alg.ne_zero _ _ h2
  have k3 := L.alg.ne_zero _ _ h5
  have e : ∀ T : 𝕜, κ * (P.pow (A * W⁻¹) s * (P.pow W p * P.pow W ((m + 1) * N⁻¹))) * N⁻¹ * (P.pow y (κ * ((m + 1) * N⁻¹) + -1) * T * (N * κ⁻¹ * A * y * v⁻¹ * W⁻¹)) =
      κ * (P.pow (A * W⁻¹) s * (P.pow W p * P.pow W ((m + 1) * N⁻¹))) * N⁻¹ * (P.pow y (κ * ((m + 1) * N⁻¹) + -1) * y * T * (N * κ⁻¹ * A * v⁻¹ * W⁻¹)) := fun T => by ring
  rw [e, h4]
  generalize P.pow (A * W⁻¹) s = S at k3 ⊢
  generalize P.pow W ((m + 1) * N⁻¹) = M at k2 ⊢
  generalize P.pow W p = F
  field_simp

/-- Over ℝ, for `v > 0`, `W > 0` and `A > 0`, every power splits. -/
theorem isQuotientOfRootsAt_real {E : HeadInterpretation ℝ} {A W N κ m s v : ℝ} (κ0 : κ ≠ 0) (N0 : N ≠ 0) (hv : 0 < v) (hW : 0 < W) (hA : 0 < A) :
    IsQuotientOfRootsAt (PowerExtension.realWithHeads E) A W N κ m s v (v ^ (N * κ⁻¹) * (W ^ κ⁻¹)⁻¹) := by
  have hZ : 0 < v ^ (N * κ⁻¹) := Real.rpow_pos_of_pos hv _
  have hR : 0 < W ^ κ⁻¹ := Real.rpow_pos_of_pos hW _
  have hy := mul_pos hZ (inv_pos.2 hR)
  have key : ∀ r : ℝ, (v ^ (N * κ⁻¹) * (W ^ κ⁻¹)⁻¹) ^ r = v ^ (N * κ⁻¹ * r) * (W ^ (κ⁻¹ * r))⁻¹ := fun r => by
    rw [Real.mul_rpow hZ.le (inv_pos.2 hR).le, Real.inv_rpow hR.le, ← Real.rpow_mul hv.le, ← Real.rpow_mul hW.le]
  have hq := div_rpow_mul_rpow_of_pos (s := s) hW (.inl hA)
  refine ⟨⟨.inl hy, (key κ).trans ?_⟩, ⟨.inl hy, ?_⟩, .inl hW, hq.1, .inl hA, .inl hW, hq.2⟩
  · rw [inv_mul_cancel_right₀ κ0, inv_mul_cancel₀ κ0, Real.rpow_one]; rfl
  · change (v ^ (N * κ⁻¹) * (W ^ κ⁻¹)⁻¹) ^ (κ * ((m + 1) * N⁻¹) + -1) * (v ^ (N * κ⁻¹) * (W ^ κ⁻¹)⁻¹) = v ^ m * v * (W ^ ((m + 1) * N⁻¹))⁻¹
    rw [← Real.rpow_add_one hy.ne', key, ← Real.rpow_add_one hv.ne']
    congr 2
    · field_simp; ring
    · congr 1; field_simp; ring

/-- The arguments of `U` and `W` off the cut differ by less than `π` if `Im(U conj W)` has the sign of `Im U` wherever `U` and `W` lie on different sides of the real axis. -/
theorem abs_arg_sub_arg_lt_pi {U W : ℂ} (hU : U ∈ Complex.slitPlane) (hW : W ∈ Complex.slitPlane)
    (h1 : 0 < U.im → W.im < 0 → 0 < U.im * W.re - U.re * W.im) (h2 : U.im < 0 → 0 < W.im → U.im * W.re - U.re * W.im < 0) :
    |U.arg - W.arg| < Real.pi := by
  have k1 := Complex.neg_pi_lt_arg U
  have k2 := lt_of_le_of_ne (Complex.arg_le_pi U) (Complex.slitPlane_arg_ne_pi hU)
  have k3 := Complex.neg_pi_lt_arg W
  have k4 := lt_of_le_of_ne (Complex.arg_le_pi W) (Complex.slitPlane_arg_ne_pi hW)
  have hs : ‖U‖ * ‖W‖ * Real.sin (U.arg - W.arg) = U.im * W.re - U.re * W.im := by
    rw [Real.sin_sub, ← Complex.norm_mul_sin_arg U, ← Complex.norm_mul_cos_arg U, ← Complex.norm_mul_sin_arg W, ← Complex.norm_mul_cos_arg W]
    ring
  have hN : 0 ≤ ‖U‖ * ‖W‖ := by positivity
  rw [abs_lt]
  constructor
  · by_contra h
    have h5 : U.im < 0 := Complex.arg_neg_iff.1 (by linarith)
    have h6 : 0 < W.im := by
      by_contra h7
      rcases (not_lt.1 h7).lt_or_eq with h8 | h8
      · linarith [Complex.arg_neg_iff.2 h8]
      · rcases hW with h9 | h9
        · linarith [Complex.arg_eq_zero_iff.2 ⟨h9.le, h8⟩]
        · exact h9 h8
    have h7 := h2 h5 h6
    rw [← hs, ← Real.sin_add_two_pi] at h7
    exact absurd h7 (not_lt.2 (mul_nonneg hN (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))))
  · by_contra h
    have h6 : W.im < 0 := Complex.arg_neg_iff.1 (by linarith)
    have h5 : 0 < U.im := by
      by_contra h7
      rcases (not_lt.1 h7).lt_or_eq with h8 | h8
      · linarith [Complex.arg_neg_iff.2 h8]
      · rcases hU with h9 | h9
        · linarith [Complex.arg_eq_zero_iff.2 ⟨h9.le, h8⟩]
        · exact h9 h8
    have h7 := h1 h5 h6
    rw [← hs, ← Real.sin_sub_two_pi] at h7
    exact absurd h7 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hN (Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith))))

/-- For a real `ν` from -1 to 1 and `v` off the cut, `x^ν` is off the cut and has the argument `ν arg x`. -/
theorem arg_cpow_ofReal {v : ℂ} {ν : ℝ} (hv : v ∈ Complex.slitPlane) (h1 : -1 ≤ ν) (h2 : ν ≤ 1) : v ^ (ν : ℂ) ∈ Complex.slitPlane ∧ (v ^ (ν : ℂ)).arg = ν * v.arg := by
  have v0 := Complex.slitPlane_ne_zero hv
  have hθ : |ν * v.arg| < Real.pi := by
    rw [abs_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨h1, h2⟩)) (abs_lt.2 ⟨Complex.neg_pi_lt_arg v, ?_⟩)
    exact lt_of_le_of_ne (Complex.arg_le_pi v) (Complex.slitPlane_arg_ne_pi hv)
  have hi : (Complex.log v * (ν : ℂ)).im = ν * v.arg := by rw [Complex.im_mul_ofReal, Complex.log_im]; ring
  have hθ' := abs_lt.1 hθ
  have e : (v ^ (ν : ℂ)).arg = ν * v.arg := by
    rw [← Complex.log_im, Complex.cpow_def_of_ne_zero v0, Complex.log_exp (by rw [hi]; exact hθ'.1) (by rw [hi]; exact hθ'.2.le), hi]
  exact ⟨Complex.mem_slitPlane_iff_arg.2 ⟨by rw [e]; exact hθ'.2.ne, by rw [Complex.cpow_def_of_ne_zero v0]; exact Complex.exp_ne_zero _⟩, e⟩

/-- For real `a > 0`, `b`, `c ≥ 0` and `d`, and `Z`, `a + b Z` and `c + d Z` off the cut, the arguments of the two binomials differ by less than `π`. -/
theorem abs_arg_binomial_sub_arg_binomial_lt_pi {a b c d Z : ℂ} (ha : 0 < a.re ∧ a.im = 0) (hb : b.im = 0) (hc : 0 ≤ c.re ∧ c.im = 0) (hd : d.im = 0)
    (hW : a + b * Z ∈ Complex.slitPlane) (hD : c + d * Z ∈ Complex.slitPlane) : |(c + d * Z).arg - (a + b * Z).arg| < Real.pi := by
  have e1 : (a + b * Z).im = b.re * Z.im := by simp [ha.2, hb]
  have e2 : (c + d * Z).im = d.re * Z.im := by simp [hc.2, hd]
  have e3 : (c + d * Z).im * (a + b * Z).re - (c + d * Z).re * (a + b * Z).im = a.re * (c + d * Z).im - c.re * (a + b * Z).im := by
    rw [e1, e2]; simp [hb, hd]; ring
  refine abs_arg_sub_arg_lt_pi hD hW (fun h1 h2 => ?_) fun h1 h2 => ?_ <;> rw [e3]
  · linarith [mul_pos ha.1 h1, mul_nonpos_of_nonneg_of_nonpos hc.1 h2.le]
  · linarith [mul_neg_of_pos_of_neg ha.1 h1, mul_nonneg hc.1 h2.le]
/-- Over ℂ, for a real `n ≠ 0` from -1 to 1, `a > 0`, a real `b`, `x` and `w` off the cut and a positive integer `k`: `log y = (n log x - log w)/k` for `y = x^(n/k)/w^(1/k)`, and every power splits. -/
theorem isQuotientOfRootsAt_complex {E : HeadInterpretation ℂ} {a b n m s v : ℂ} {ν : ℝ} {k : ℕ} (k0 : k ≠ 0) (hn : n = ν) (n0 : n ≠ 0) (hv : v ∈ Complex.slitPlane)
    (h1 : -1 ≤ ν) (h2 : ν ≤ 1) (ha : 0 < a.re ∧ a.im = 0) (hb : b.im = 0) (hwS : a + b * v ^ n ∈ Complex.slitPlane) :
    IsQuotientOfRootsAt (PowerExtension.complexWithHeads E) a (a + b * v ^ n) n k m s v (v ^ (n * (k : ℂ)⁻¹) * ((a + b * v ^ n) ^ (k : ℂ)⁻¹)⁻¹) := by
  subst hn
  obtain ⟨hz, h3⟩ := arg_cpow_ofReal hv h1 h2
  have hd : |ν * v.arg - (a + b * v ^ (ν : ℂ)).arg| < Real.pi := by
    have h := abs_arg_binomial_sub_arg_binomial_lt_pi (c := 0) (d := 1) (Z := v ^ (ν : ℂ)) ha hb (by simp) (by simp) hwS (by simpa using hz)
    rwa [zero_add, one_mul, h3] at h
  have v0 := Complex.slitPlane_ne_zero hv
  have kC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 k0
  have a0 : a ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl _ ha.1
  generalize a + b * v ^ (ν : ℂ) = w at *
  have w0 := Complex.slitPlane_ne_zero hwS
  have hlog : Complex.log (a * w⁻¹) = Complex.log a - Complex.log w := by
    have ea : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [ha.2])
    rw [ea, Complex.log_ofReal_mul ha.1 (inv_ne_zero w0), Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hwS), Complex.ofReal_log ha.1.le]; ring
  have U0 : a * w⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero w0)
  have aS : a ∈ Complex.slitPlane := .inl ha.1
  have ratio : (PowerExtension.complexWithHeads E).powDefined (a * w⁻¹) s := .inl (Complex.mem_slitPlane_iff_arg.2 ⟨by
    rw [← Complex.log_im, hlog, Complex.sub_im, Complex.log_im, Complex.log_im, Complex.arg_eq_zero_iff.2 ⟨ha.1.le, ha.2⟩]
    exact fun h => absurd (Complex.neg_pi_lt_arg w) (by linarith), U0⟩)
  have split : (a * w⁻¹) ^ s * w ^ s = a ^ s := by
    rw [Complex.cpow_def_of_ne_zero U0, Complex.cpow_def_of_ne_zero w0, Complex.cpow_def_of_ne_zero a0, hlog, ← Complex.exp_add]; congr 1; ring
  -- `u = (n log x - log w)/k` is the logarithm of `y`
  have hu : (((ν : ℂ) * Complex.log v - Complex.log w) * (k : ℂ)⁻¹).im = (ν * v.arg - w.arg) * (k : ℝ)⁻¹ := by
    rw [show (k : ℂ)⁻¹ = (((k : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal, Complex.sub_im, Complex.im_ofReal_mul, Complex.log_im, Complex.log_im]
  have hk : (0 : ℝ) < (k : ℝ)⁻¹ ∧ (k : ℝ)⁻¹ ≤ 1 := ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 k0)⟩
  have hu2 := abs_lt.1 (show |(ν * v.arg - w.arg) * (k : ℝ)⁻¹| < Real.pi by
    rw [abs_mul, abs_of_pos hk.1]; exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) hk.2) hd)
  have hy : v ^ ((ν : ℂ) * (k : ℂ)⁻¹) * (w ^ (k : ℂ)⁻¹)⁻¹ = Complex.exp (((ν : ℂ) * Complex.log v - Complex.log w) * (k : ℂ)⁻¹) := by
    rw [Complex.cpow_def_of_ne_zero v0, Complex.cpow_def_of_ne_zero w0, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; ring
  have y0 : v ^ ((ν : ℂ) * (k : ℂ)⁻¹) * (w ^ (k : ℂ)⁻¹)⁻¹ ≠ 0 := by rw [hy]; exact Complex.exp_ne_zero _
  have hylog : Complex.log (v ^ ((ν : ℂ) * (k : ℂ)⁻¹) * (w ^ (k : ℂ)⁻¹)⁻¹) = ((ν : ℂ) * Complex.log v - Complex.log w) * (k : ℂ)⁻¹ := by
    rw [hy, Complex.log_exp (by rw [hu]; exact hu2.1) (by rw [hu]; exact hu2.2.le)]
  have hyS : v ^ ((ν : ℂ) * (k : ℂ)⁻¹) * (w ^ (k : ℂ)⁻¹)⁻¹ ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_arg.2 ⟨by rw [← Complex.log_im, hylog, hu]; exact hu2.2.ne, y0⟩
  have key : ∀ r : ℂ, (v ^ ((ν : ℂ) * (k : ℂ)⁻¹) * (w ^ (k : ℂ)⁻¹)⁻¹) ^ ((k : ℂ) * r) = v ^ ((ν : ℂ) * r) * (w ^ r)⁻¹ := fun r => by
    rw [Complex.cpow_def_of_ne_zero y0, hylog, Complex.cpow_def_of_ne_zero v0, Complex.cpow_def_of_ne_zero w0, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1; field_simp; ring
  refine ⟨⟨.inl hyS, ?_⟩, ⟨.inl hyS, ?_⟩, .inl hwS, ratio, .inl aS, .inl hwS, split⟩
  · have h5 := key 1
    rw [mul_one, mul_one, Complex.cpow_one] at h5
    exact h5
  · change (v ^ ((ν : ℂ) * (k : ℂ)⁻¹) * (w ^ (k : ℂ)⁻¹)⁻¹) ^ ((k : ℂ) * ((m + 1) * (ν : ℂ)⁻¹) + -1) * (v ^ ((ν : ℂ) * (k : ℂ)⁻¹) * (w ^ (k : ℂ)⁻¹)⁻¹) = v ^ m * v * (w ^ ((m + 1) * (ν : ℂ)⁻¹))⁻¹
    have h5 : ∀ (z r : ℂ), z ≠ 0 → z ^ (r + -1) * z = z ^ r := fun z r hz => by
      rw [Complex.cpow_add _ _ hz, Complex.cpow_neg_one, inv_mul_cancel_right₀ hz]
    have h6 : v ^ m * v = v ^ (m + 1) := by rw [Complex.cpow_add _ _ v0, Complex.cpow_one]
    rw [h5 _ _ y0, key, h6]
    congr 2; field_simp

/-- `0 < a` over ℂ says that `a` is a positive real number. -/
theorem re_pos_of_lt {E : HeadInterpretation ℂ} {a : ℂ} (h : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 a) : 0 < a.re ∧ a.im = 0 :=
  ⟨by simpa using h.2.2, h.2.1⟩

/-- `0 ≤ b` or `b ≤ 0` over ℂ says that `b` is a real number. -/
theorem im_eq_zero_of_real {E : HeadInterpretation ℂ} {b : ℂ} (h : ((FieldInterpretation.complex.withHeadInterpretation E).lt 0 b ∨ b = 0) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt b 0 ∨ 0 = b) :
    b.im = 0 := by
  rcases h with (h | rfl) | h | rfl
  · exact h.2.1
  · simp
  · simpa using h.1
  · simp

/-- `0 ≤ b` over ℂ says that `b` is a nonnegative real number. -/
theorem re_nonneg_of_lt_or_eq {E : HeadInterpretation ℂ} {b : ℂ} (h : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 b ∨ b = 0) : 0 ≤ b.re ∧ b.im = 0 := by
  rcases h with h | rfl
  · exact ⟨(re_pos_of_lt h).1.le, h.2.1⟩
  · simp

/-- The conditions of the rules over ℂ in the form that `isQuotientOfRootsAt_complex` needs. -/
theorem isQuotientOfRootsAt_complex_of_conditions {E : HeadInterpretation ℂ} {a b n m s v : ℂ} {k : ℕ} (k0 : k ≠ 0) (n0 : n ≠ 0)
    (ha : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 a)
    (hb : ((FieldInterpretation.complex.withHeadInterpretation E).lt 0 b ∨ b = 0) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt b 0 ∨ 0 = b)
    (h1 : (FieldInterpretation.complex.withHeadInterpretation E).lt (-1) n ∨ n = -1)
    (h2 : (FieldInterpretation.complex.withHeadInterpretation E).lt n 1 ∨ 1 = n) (hv : v ∈ Complex.slitPlane) (hw : a + b * v ^ n ∈ Complex.slitPlane) :
    IsQuotientOfRootsAt (PowerExtension.complexWithHeads E) a (a + b * v ^ n) n k m s v (v ^ (n * (k : ℂ)⁻¹) * ((a + b * v ^ n) ^ (k : ℂ)⁻¹)⁻¹) := by
  obtain ⟨ν, hn, h3, h4⟩ := exists_real_of_mem_Icc h1 h2
  exact isQuotientOfRootsAt_complex k0 hn n0 hv h3 h4 (re_pos_of_lt ha) (im_eq_zero_of_real hb) hw

/-- The same with a further factor `(c + d v^N)^q`: `v^m W^p D^q = (κ A^s/N) y^(κ (m + 1)/N - 1) (c - (B c - A d) y^κ)^q (1 - B y^κ)^(-s - q - 1) y'`. -/
theorem InterpretationLaws.quotient_of_roots_integrand_with_factor (L : InterpretationLaws I P) {A B W N κ m p s v y c d q : 𝕜} (hs : s = p + (m + 1) * N⁻¹) (κ0 : κ ≠ 0) (N0 : N ≠ 0)
    (v0 : v ≠ 0) (hW : W = A + B * P.pow v N) (hp : P.powDefined W p) (h : IsQuotientOfRootsAt P A W N κ m s v y) (hq : P.powDefined (A * W⁻¹) q)
    (hD : P.powDefined (A * W⁻¹ * (c + d * P.pow v N)) q ∧ P.pow (A * W⁻¹ * (c + d * P.pow v N)) q = P.pow (A * W⁻¹) q * P.pow (c + d * P.pow v N) q) :
    P.powDefined (c + -1 * (B * c + -1 * A * d) * P.pow y κ) q ∧ P.powDefined (1 + -1 * B * P.pow y κ) (s + q + 1) ∧ P.pow (1 + -1 * B * P.pow y κ) (s + q + 1) ≠ 0 ∧
      P.pow v m * P.pow W p * P.pow (c + d * P.pow v N) q = κ * P.pow A s * N⁻¹ * (P.pow y (κ * ((m + 1) * N⁻¹) + -1) * P.pow (c + -1 * (B * c + -1 * A * d) * P.pow y κ) q *
        (P.pow (1 + -1 * B * P.pow y κ) (s + q + 1))⁻¹ * (N * κ⁻¹ * A * y * v⁻¹ * W⁻¹)) := by
  obtain ⟨k1, k2, k3⟩ := L.quotient_of_roots_integrand hs κ0 N0 v0 hW hp h
  have W0 := L.pow.ne_zero _ _ hp
  have e1 : c + -1 * (B * c + -1 * A * d) * P.pow y κ = A * W⁻¹ * (c + d * P.pow v N) := by
    rw [h.pow_κ.2]
    have e : A = W - B * P.pow v N := by rw [hW]; ring
    rw [e]
    generalize P.pow v N = X
    field_simp
    ring
  have e2 : 1 + -1 * B * P.pow y κ = A * W⁻¹ := by rw [h.pow_κ.2, one_sub_mul_quotient W0 hW]
  rw [e2] at k1 k2 k3
  rw [e1, e2, k3, hD.2]
  have e3 : s + q + 1 = s + 1 + q := by ring
  have k4 := L.alg.add _ _ _ k1 hq
  have k5 := L.alg.ne_zero _ _ hq
  rw [e3, k4.2]
  refine ⟨hD.1, k4.1, mul_ne_zero k2 k5, ?_⟩
  generalize P.pow (A * W⁻¹) q = T at k5 ⊢
  generalize P.pow (A * W⁻¹) (s + 1) = S at k2 ⊢
  field_simp

/-- Over ℝ, for `U > 0`, `(U D)^q = U^q D^q` wherever `D^q` has a value. -/
theorem powDefined_mul_real_of_pos {E : HeadInterpretation ℝ} {U D q : ℝ} (hU : 0 < U) (hD : (PowerExtension.realWithHeads E).powDefined D q) :
    (PowerExtension.realWithHeads E).powDefined (U * D) q ∧ (PowerExtension.realWithHeads E).pow (U * D) q = (PowerExtension.realWithHeads E).pow U q * (PowerExtension.realWithHeads E).pow D q := by
  refine ⟨hD.imp (fun h => mul_pos hU h) fun h => ⟨mul_ne_zero hU.ne' h.1, h.2⟩, ?_⟩
  exact (rpow_mul_rpow_of_pos_or_int (.inl hU) hD).symm

/-- Over ℂ, for `a > 0`, `c ≥ 0`, real `b` and `d`, and `W = a + b Z` off the cut: `(a/W D)^q = (a/W)^q D^q` for `D = c + d Z`. For an integer `q` it holds for every `c` and `d`. -/
theorem powDefined_mul_complex_of_binomials {E : HeadInterpretation ℂ} {a b c d Z q : ℂ} (ha : 0 < a.re ∧ a.im = 0) (hb : b.im = 0) (hW : a + b * Z ∈ Complex.slitPlane)
    (hD : (PowerExtension.complexWithHeads E).powDefined (c + d * Z) q) (hq : (∃ k : ℤ, q = k) ∨ (0 ≤ c.re ∧ c.im = 0) ∧ d.im = 0) :
    (PowerExtension.complexWithHeads E).powDefined (a * (a + b * Z)⁻¹ * (c + d * Z)) q ∧
      (a * (a + b * Z)⁻¹ * (c + d * Z)) ^ q = (a * (a + b * Z)⁻¹) ^ q * (c + d * Z) ^ q := by
  have L := InterpretationLaws.complexWithHeads E
  have a0 : a ≠ 0 := fun h => by rw [h] at ha; exact lt_irrefl _ ha.1
  have D0 := L.pow.ne_zero _ _ hD
  have U0 : a * (a + b * Z)⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero (Complex.slitPlane_ne_zero hW))
  have T0 := mul_ne_zero U0 D0
  rcases hD.symm with ⟨-, k, rfl⟩ | hDS
  · exact ⟨.inr ⟨T0, k, rfl⟩, by simp only [Complex.cpow_intCast, mul_zpow]⟩
  rcases hq with ⟨k, rfl⟩ | ⟨hc, hd⟩
  · exact ⟨.inr ⟨T0, k, rfl⟩, by simp only [Complex.cpow_intCast, mul_zpow]⟩
  have h := abs_lt.1 (abs_arg_binomial_sub_arg_binomial_lt_pi ha hb hc hd hW hDS)
  generalize a + b * Z = w at *
  generalize c + d * Z = D at *
  have hU : (a * w⁻¹).arg = -w.arg := by
    have ea : a = ((a.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [ha.2])
    rw [ea, Complex.arg_real_mul _ ha.1, Complex.arg_inv, ite_eq_right (Complex.slitPlane_arg_ne_pi hW)]
  have hsum : -Real.pi < (a * w⁻¹).arg + D.arg ∧ (a * w⁻¹).arg + D.arg < Real.pi := by rw [hU]; constructor <;> linarith
  have hlog := Complex.log_mul U0 D0 ⟨hsum.1, hsum.2.le⟩
  refine ⟨.inl (Complex.mem_slitPlane_iff_arg.2 ⟨?_, T0⟩), ?_⟩
  · rw [← Complex.log_im, hlog, Complex.add_im, Complex.log_im, Complex.log_im]; exact hsum.2.ne
  · rw [Complex.cpow_def_of_ne_zero T0, hlog, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero U0, ← Complex.cpow_def_of_ne_zero D0]

/-- `powDefined_mul_complex_of_binomials` with the conditions of the rules. -/
theorem powDefined_mul_complex_of_conditions {E : HeadInterpretation ℂ} {a b c d Z q : ℂ} (ha : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 a)
    (hb : ((FieldInterpretation.complex.withHeadInterpretation E).lt 0 b ∨ b = 0) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt b 0 ∨ 0 = b) (hW : a + b * Z ∈ Complex.slitPlane)
    (hD : (PowerExtension.complexWithHeads E).powDefined (c + d * Z) q)
    (hc : (∃ k : ℤ, q = k) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt 0 c)
    (hd : (∃ k : ℤ, q = k) ∨ ((FieldInterpretation.complex.withHeadInterpretation E).lt 0 d ∨ d = 0) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt d 0 ∨ 0 = d) :
    (PowerExtension.complexWithHeads E).powDefined (a * (a + b * Z)⁻¹ * (c + d * Z)) q ∧
      (a * (a + b * Z)⁻¹ * (c + d * Z)) ^ q = (a * (a + b * Z)⁻¹) ^ q * (c + d * Z) ^ q := by
  refine powDefined_mul_complex_of_binomials (re_pos_of_lt ha) (im_eq_zero_of_real hb) hW hD ?_
  rcases hc with h | hc
  · exact .inl h
  rcases hd with h | hd
  · exact .inl h
  · exact .inr ⟨⟨(re_pos_of_lt hc).1.le, hc.2.1⟩, im_eq_zero_of_real hd⟩

/-- Over ℂ, for `a₁, a₂ > 0`, a real `b₁` and `a₂ b₁ + a₁ b₂ = 0`: the imaginary parts of `W₁ = a₁ + b₁ Z` and `W₂ = a₂ + b₂ Z` don't have the same sign, so `(W₁ W₂)^r = W₁^r W₂^r` off the cuts. -/
theorem mul_binomials_complex {a₁ b₁ a₂ b₂ Z : ℂ} (h1 : 0 < a₁.re ∧ a₁.im = 0) (h2 : 0 < a₂.re ∧ a₂.im = 0) (hb : b₁.im = 0) (hab : a₂ * b₁ + a₁ * b₂ = 0)
    (hW1 : a₁ + b₁ * Z ∈ Complex.slitPlane) (hW2 : a₂ + b₂ * Z ∈ Complex.slitPlane) :
    (b₁ * b₂).im = 0 ∧ (a₁ + b₁ * Z) * (a₂ + b₂ * Z) ∈ Complex.slitPlane ∧ ∀ r : ℂ, ((a₁ + b₁ * Z) * (a₂ + b₂ * Z)) ^ r = (a₁ + b₁ * Z) ^ r * (a₂ + b₂ * Z) ^ r := by
  have k1 : a₂.re * b₁.re + a₁.re * b₂.re = 0 := by have h := congrArg Complex.re hab; simpa [h1.2, h2.2, hb] using h
  have k2 : b₂.im = 0 := by
    have h := congrArg Complex.im hab
    simp [h1.2, h2.2, hb] at h
    exact h.resolve_left fun h => absurd h1.1 (by simp [h])
  have e1 : (a₁ + b₁ * Z).im = b₁.re * Z.im := by simp [h1.2, hb]
  have e2 : (a₂ + b₂ * Z).im = b₂.re * Z.im := by simp [h2.2, k2]
  have k3 : b₁.re * b₂.re ≤ 0 := by
    have h : a₁.re * (b₁.re * b₂.re) = -(a₂.re * b₁.re ^ 2) := by linear_combination b₁.re * k1
    by_contra h3
    nlinarith [mul_pos h1.1 (not_le.1 h3), mul_nonneg h2.1.le (sq_nonneg b₁.re)]
  have k4 : (a₁ + b₁ * Z).im * (a₂ + b₂ * Z).im ≤ 0 := by
    rw [e1, e2]; nlinarith [mul_nonneg (neg_nonneg.2 k3) (sq_nonneg Z.im)]
  refine ⟨by simp [hb, k2], ?_⟩
  generalize a₁ + b₁ * Z = W at *
  generalize a₂ + b₂ * Z = V at *
  have hV : (starRingEnd ℂ V).arg = -V.arg := by rw [Complex.arg_conj, ite_eq_right (Complex.slitPlane_arg_ne_pi hW2)]
  have hS : starRingEnd ℂ V ∈ Complex.slitPlane := by
    rcases hW2 with h | h
    · exact .inl (by simpa using h)
    · exact .inr (by simpa using h)
  have h := abs_lt.1 (abs_arg_sub_arg_lt_pi hW1 hS (fun h3 h4 => by rw [Complex.conj_im] at h4; nlinarith [mul_pos h3 (neg_lt_zero.1 h4)])
    fun h3 h4 => by rw [Complex.conj_im] at h4; nlinarith [mul_pos_of_neg_of_neg h3 (neg_pos.1 h4)])
  rw [hV, sub_neg_eq_add] at h
  have W0 := Complex.slitPlane_ne_zero hW1
  have V0 := Complex.slitPlane_ne_zero hW2
  have hlog := Complex.log_mul W0 V0 ⟨h.1, h.2.le⟩
  refine ⟨Complex.mem_slitPlane_iff_arg.2 ⟨?_, mul_ne_zero W0 V0⟩, fun r => ?_⟩
  · rw [← Complex.log_im, hlog, Complex.add_im, Complex.log_im, Complex.log_im]; exact h.2.ne
  · rw [Complex.cpow_def_of_ne_zero (mul_ne_zero W0 V0), hlog, add_mul, Complex.exp_add, ← Complex.cpow_def_of_ne_zero W0, ← Complex.cpow_def_of_ne_zero V0]

/-- What the rule for `x^m W₁^p W₂^p` needs over ℂ, for a real `2 n` from -1 to 1. -/
theorem isQuotientOfRootsAt_complex_of_product {E : HeadInterpretation ℂ} {a₁ b₁ a₂ b₂ n m s v : ℂ} {k : ℕ} (k0 : k ≠ 0) (n0 : n ≠ 0)
    (h1 : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 a₁) (h2 : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 a₂)
    (hb : ((FieldInterpretation.complex.withHeadInterpretation E).lt 0 b₁ ∨ b₁ = 0) ∨ (FieldInterpretation.complex.withHeadInterpretation E).lt b₁ 0 ∨ 0 = b₁)
    (h3 : (FieldInterpretation.complex.withHeadInterpretation E).lt (-1) (2 * n) ∨ 2 * n = -1)
    (h4 : (FieldInterpretation.complex.withHeadInterpretation E).lt (2 * n) 1 ∨ 1 = 2 * n) (hab : a₂ * b₁ + a₁ * b₂ = 0)
    (hv : v ∈ Complex.slitPlane) (hW1 : a₁ + b₁ * v ^ n ∈ Complex.slitPlane) (hW2 : a₂ + b₂ * v ^ n ∈ Complex.slitPlane) :
    IsQuotientOfRootsAt (PowerExtension.complexWithHeads E) (a₁ * a₂) ((a₁ + b₁ * v ^ n) * (a₂ + b₂ * v ^ n)) (2 * n) k m s v
      (v ^ (2 * n * (k : ℂ)⁻¹) * ((a₁ + b₁ * v ^ n) ^ (k : ℂ)⁻¹ * (a₂ + b₂ * v ^ n) ^ (k : ℂ)⁻¹)⁻¹) := by
  have p1 := re_pos_of_lt h1
  have p2 := re_pos_of_lt h2
  obtain ⟨q1, q2, q3⟩ := mul_binomials_complex p1 p2 (im_eq_zero_of_real hb) hab hW1 hW2
  obtain ⟨ν, hν, r1, r2⟩ := exists_real_of_mem_Icc h3 h4
  have e1 : (a₁ + b₁ * v ^ n) * (a₂ + b₂ * v ^ n) = a₁ * a₂ + b₁ * b₂ * v ^ (2 * n) := by
    rw [two_mul, Complex.cpow_add _ _ (Complex.slitPlane_ne_zero hv)]; linear_combination v ^ n * hab
  rw [← q3]
  rw [e1] at q2 ⊢
  exact isQuotientOfRootsAt_complex k0 hν (mul_ne_zero two_ne_zero n0) hv r1 r2 ⟨by simp [p1.2, p2.2, mul_pos p1.1 p2.1], by simp [p1.2, p2.2]⟩ q1 q2

/-- The cut of `a + b x^n` is thin, for every `a` that is not on it and `n ≠ 0`. -/
theorem branchCutsAreThin_binomial {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr} {x a b n : String} (ax : a ≠ x) (bx : b ≠ x) (nx : n ≠ x)
    (hF : containsSubterm (.pow (.var x) (.var n)) F = true)
    (hcs : ∀ env : String → ℂ, (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) → env n ≠ 0 ∧ env a ∈ Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F [.app2 .add (.var a) (.app2 .mul (.var b) (.pow (.var x) (.var n)))] := by
  refine branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane b (branchCutsAreThin_of_defined_near_and_varying fun env hc t h e he => ?_) fun env h0 hc v hv e he => ?_
  · obtain rfl := List.mem_singleton.1 he
    obtain ⟨hb, hc⟩ := List.forall_mem_cons.1 hc
    have hb : env b ≠ 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hb
    have h1 := h.mono fun v hv => (definedWithPowers_of_containsSubterm _ hF).1 hv
    refine ⟨h1.filter_mono nhdsWithin_le_nhds |>.mono fun v hv => ⟨trivial, trivial, hv⟩, ?_⟩
    refine ((hasNonzeroDerivativeNear_mul_pow (E := E) bx nx hb (hcs env hc).1 h1).const_add (env a)).congr fun v => by simp [evalWithPowers, ax]
  · obtain rfl := List.mem_singleton.1 he
    refine ⟨⟨trivial, trivial, (definedWithPowers_of_containsSubterm _ hF).1 hv⟩, ?_⟩
    simpa [evalWithPowers, h0, ax, bx] using (hcs env hc).2

/-- Over ℝ, for `a > 0`, and `c > 0` or `d > 0`, `b ≥ 0`: both `a + b x^n` and `c + d x^n` are positive near a point `x > 0`. -/
theorem exists_pos_of_real_binomials_pos {a b c d n : ℝ} (n0 : n ≠ 0) (ha : 0 < a) (h : 0 < c ∨ 0 < d ∧ 0 ≤ b) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 < a + b * v ^ n ∧ 0 < c + d * v ^ n := by
  rcases h with hc | ⟨hd, hb⟩
  · obtain ⟨s, hs, h⟩ := exists_pos_of_real_binomial_pos (b := -(|b| + |d|)) n0 (.inl (lt_min ha hc))
    refine ⟨s, hs, h.mono fun v ⟨h1, h2⟩ => ⟨h1, ?_⟩⟩
    have hz := Real.rpow_pos_of_pos h1 n
    generalize v ^ n = z at h2 hz ⊢
    have g1 := min_le_left a c
    have g2 := min_le_right a c
    have g3 := mul_le_mul_of_nonneg_right (neg_abs_le b) hz.le
    have g4 := mul_le_mul_of_nonneg_right (neg_abs_le d) hz.le
    have g5 := mul_nonneg (abs_nonneg b) hz.le
    have g6 := mul_nonneg (abs_nonneg d) hz.le
    constructor <;> nlinarith
  · obtain ⟨s, hs, h⟩ := exists_pos_of_real_binomial_pos (a := c) n0 (.inr hd)
    exact ⟨s, hs, h.mono fun v ⟨h1, h2⟩ => ⟨h1, add_pos_of_pos_of_nonneg ha (mul_nonneg hb (Real.rpow_nonneg h1.le _)), h2⟩⟩

/-- `(a₁ + b₁ X)(a₂ + b₂ X) = a₁ a₂ + b₁ b₂ X²` for `a₂ b₁ + a₁ b₂ = 0`, over ℝ with `X = v^n`, `v > 0`. -/
theorem mul_binomials_real {a₁ b₁ a₂ b₂ n v : ℝ} (h : a₂ * b₁ + a₁ * b₂ = 0) (hv : 0 < v) :
    (a₁ + b₁ * v ^ n) * (a₂ + b₂ * v ^ n) = a₁ * a₂ + b₁ * b₂ * v ^ (2 * n) := by
  rw [two_mul, Real.rpow_add hv]; linear_combination v ^ n * h

/-- `R' = R W'/(κ W)` for `R = w₁^(1/κ) w₂^(1/κ)` and `W = w₁ w₂ = a₁ a₂ + b₁ b₂ x^(2 n)`. -/
theorem InterpretationLaws.hasStrictDerivAt_product_of_roots (L : InterpretationLaws I P) {a₁ b₁ a₂ b₂ n κ v X : 𝕜} (h : a₂ * b₁ + a₁ * b₂ = 0) (hX : X = P.pow v n * P.pow v n)
    (h0 : P.powDefined v n) (h1 : P.powDefined (a₁ + b₁ * P.pow v n) κ⁻¹) (h2 : P.powDefined (a₂ + b₂ * P.pow v n) κ⁻¹) :
    HasStrictDerivAt (fun x => P.pow (a₁ + b₁ * P.pow x n) κ⁻¹ * P.pow (a₂ + b₂ * P.pow x n) κ⁻¹)
      (κ⁻¹ * (P.pow (a₁ + b₁ * P.pow v n) κ⁻¹ * P.pow (a₂ + b₂ * P.pow v n) κ⁻¹) * (b₁ * b₂ * (2 * n * X * v⁻¹)) * ((a₁ + b₁ * P.pow v n) * (a₂ + b₂ * P.pow v n))⁻¹) v := by
  refine ((L.hasStrictDerivAt_root_of_binomial h0 h1).fun_mul (L.hasStrictDerivAt_root_of_binomial h0 h2)).congr_deriv ?_
  have w1 := L.pow.ne_zero _ _ h1
  have w2 := L.pow.ne_zero _ _ h2
  have v0 := L.pow.ne_zero _ _ h0
  subst hX
  generalize P.pow (a₁ + b₁ * P.pow v n) κ⁻¹ = R₁
  generalize P.pow (a₂ + b₂ * P.pow v n) κ⁻¹ = R₂
  generalize P.pow v n = Z at *
  have key : b₁ * (a₁ + b₁ * Z)⁻¹ + b₂ * (a₂ + b₂ * Z)⁻¹ = 2 * b₁ * b₂ * Z * ((a₁ + b₁ * Z) * (a₂ + b₂ * Z))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ (mul_ne_zero w1 w2)]
    have e1 := inv_mul_cancel₀ w1
    have e2 := inv_mul_cancel₀ w2
    linear_combination b₁ * (a₂ + b₂ * Z) * e1 + b₂ * (a₁ + b₁ * Z) * e2 + h
  linear_combination κ⁻¹ * R₁ * R₂ * n * Z * v⁻¹ * key

/-- The heads of `E`, and every function symbol equal to 1. -/
def withFunctionsEqualOne {α : Type} [One α] (E : HeadInterpretation α) : HeadInterpretation α := { E with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

/-- Function symbols don't matter for the meaning of heads. -/
theorem admits_withFunctionsEqualOne {α : Type} [One α] {E : HeadInterpretation α} {sel : HeadSemantics → Option (HeadMeaning α)} {hs : List HeadSemantics}
    (h : E.Admits sel hs) : (withFunctionsEqualOne E).Admits sel hs := fun k hk m hm => by
  have h1 := h k hk m hm
  cases m <;> exact h1

/-- A complex substitution rule with heads and without cuts, for functions equal to 1. -/
theorem exists_substitutionHolds_complex_with_functions_equal_one {r : CalculusRule} {hs : List HeadSemantics} (hr : r.shape = .antiderivSubst ∧ r.excluded = [] ∧ r.offCutComplex = [])
    (h : r.HoldsForAllExponentsWithHeads hs .complex) :
    ∃ E : HeadInterpretation ℂ, (withFunctionsEqualOne E).Admits HeadSemantics.complex hs ∧
      SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation (withFunctionsEqualOne E)) (PowerExtension.complexWithHeads (withFunctionsEqualOne E))
        r.x r.conditions r.body r.result r.integrals r.substs := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hE := admits_withFunctionsEqualOne hE
  refine ⟨E, hE, ?_⟩
  have h4 := h.2 _ hE
  rw [hr.2.2] at h4
  simpa only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.2.1, CalculusRule.HoldsForIntegrandWithPowers, hr.1] using h4

/-- `y^(-1/2)` has no value for a real `y < 0`. -/
theorem not_powDefined_neg_half {E : HeadInterpretation ℂ} {y : ℝ} (hy : y < 0) : ¬(PowerExtension.complexWithHeads E).powDefined (y : ℂ) (-(2 : ℂ)⁻¹) := fun h => by
  rcases h with h | ⟨-, k, hk⟩
  · rcases h with h | h
    · rw [Complex.ofReal_re] at h; exact lt_asymm h hy
    · exact h (Complex.ofReal_im y)
  · exact two_inv_ne_int (-k) (by push_cast; rw [← hk, neg_neg])

/-- `(i/2)^2 = -1/4`. -/
theorem half_I_sq : (Complex.I / 2) ^ 2 = -1 / 4 := by rw [div_pow, Complex.I_sq]; norm_num

end OSR.Toolkit
