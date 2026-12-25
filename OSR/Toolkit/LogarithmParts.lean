module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads

@[expose] public section

/-!
# Integration by parts with a logarithm

`∫ (y'/y) U ^ p dx = ln(y) U ^ p - p ∫ ln(y) U ^ (p - 1) U' dx`.  The logarithm enters only through its
derivative `1/y` at one point, so the lemmas serve the principal logarithm off its cut and, over ℝ,
`ln|y|` for every `y ≠ 0`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative of a function that is written in another form. -/
theorem hasDerivAt_congr_of_forall_eq {f g : 𝕜 → 𝕜} {f' g' t : 𝕜} (h : HasDerivAt g g' t) (hf : ∀ v, f v = g v)
    (hd : g' = f') : HasDerivAt f f' t := by
  rw [show f = g from funext hf]
  exact hd ▸ h

/-- `A S V + B Φ`, where the remaining integral `Φ` of `S W` cancels the derivative of `V`. -/
theorem hasDerivAt_product_add_remaining_integral {S V Φ : 𝕜 → 𝕜} {s V' W A B t : 𝕜} (hS : HasDerivAt S s t)
    (hV : HasDerivAt V V' t) (hΦ : HasDerivAt Φ (S t * W) t) (h : A * V' + B * W = 0) :
    HasDerivAt (fun v => A * (S v * V v) + B * Φ v) (A * (s * V t)) t :=
  (((hS.mul hV).const_mul A).add (hΦ.const_mul B)).congr_deriv (by linear_combination S t * h)

/-- `A ln(y) V + B Φ`, where the remaining integral `Φ` cancels the derivative of `V`. -/
theorem hasDerivAt_ln_mul_add_remaining_integral {l Y V Φ : 𝕜 → 𝕜} {y' V' W A B t : 𝕜}
    (hl : HasDerivAt l (Y t)⁻¹ (Y t)) (hY : HasDerivAt Y y' t) (hV : HasDerivAt V V' t)
    (hΦ : HasDerivAt Φ (l (Y t) * W) t) (h : A * V' + B * W = 0) :
    HasDerivAt (fun v => A * (l (Y v) * V v) + B * Φ v) (A * (y' / Y t * V t)) t :=
  (hasDerivAt_product_add_remaining_integral (hl.comp t hY) hV hΦ h).congr_deriv (by ring)

/-- `A ln(y) U ^ p + B Φ`, where the remaining integral `Φ` cancels the derivative of `U ^ p`. -/
theorem hasDerivAt_ln_mul_pow_add_remaining_integral {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) {l Y U Φ : 𝕜 → 𝕜}
    {y' U' w A B p t : 𝕜} (hl : HasDerivAt l (Y t)⁻¹ (Y t)) (hY : HasDerivAt Y y' t)
    (hU : HasDerivAt U U' t) (hp : P.powDefined (U t) p)
    (hΦ : HasDerivAt Φ (l (Y t) * P.pow (U t) (p + -1) * w) t) (h : A * (p * U') + B * w = 0) :
    HasDerivAt (fun v => A * (l (Y v) * P.pow (U v) p) + B * Φ v)
      (A * (y' / Y t * P.pow (U t) p)) t :=
  hasDerivAt_ln_mul_add_remaining_integral (W := P.pow (U t) (p + -1) * w) hl hY (hasDerivAt_pow_of_hasDerivAt K hU hp)
    (hΦ.congr_deriv (by ring)) (by
      rw [← sub_eq_add_neg, K.pow_sub_one _ (K.ne_zero _ _ hp)]
      linear_combination P.pow (U t) p * (U t)⁻¹ * h)

/-- The derivative of `a + b ln(c x ^ n)`. -/
theorem deriv_add_ln_pow {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (L : LogDerivativeLaws I) (a b : 𝕜) {c n t : 𝕜} (hp : P.powDefined t n) (hl : I.lnDefined (c * P.pow t n)) :
    HasDerivAt (fun v => a + b * I.ln (c * P.pow v n)) (b * (n * t⁻¹)) t :=
  ((ln_pow_deriv K L hp hl).const_mul b).const_add a

/-- `1/u` with the exponent `-1` in the domain of a power. -/
theorem ne_zero_of_or {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) {u : 𝕜}
    (h : ¬u = 0 ∨ P.powDefined u (-1)) : u ≠ 0 :=
  h.elim id (K.ne_zero _ _)

/-- Thin cuts: `e` varies, and the cuts `es` are thin by their shape. -/
theorem branchCutsAreThin_cons_of_varying {E : HeadInterpretation ℂ} {x : String} {cs : List Condition} {F e : Expr} {es : List Expr}
    (h1 : es.all (cutIsThinByShape cs x F) = true)
    (h2 : ∀ env : String → ℂ,
      (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env x v) F) →
          (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env x v) e) ∧
          HasNonzeroDerivativeNear t fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
            (PowerExtension.complexWithHeads E) (Function.update env x v) e) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F (e :: es) :=
  branchCutsAreThin_cons (branchCutsAreThin_of_moves h1) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e' he => by
    obtain rfl := List.mem_singleton.1 he
    exact h2 env hcs t (hF.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv).1))

/-- A positive constant factor of the argument of a logarithm, over ℂ. -/
theorem ln_pos_mul_complex (E : HeadInterpretation ℂ) (k u : ℂ) (hk : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 k) (hu : u ≠ 0) :
    (FieldInterpretation.complex.withHeadInterpretation E).ln (k * u) =
      (FieldInterpretation.complex.withHeadInterpretation E).ln k + (FieldInterpretation.complex.withHeadInterpretation E).ln u := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ k = r :=
    ⟨k.re, by simpa using hk.2.2, Complex.ext rfl (by simpa using hk.2.1)⟩
  change Complex.log (r * u) = Complex.log r + Complex.log u
  rw [Complex.log_ofReal_mul hr hu, Complex.ofReal_log hr.le]

/-- `EllipticRadicandLaws` in `complexAwayFromLogCut`, which has the same square roots and powers. -/
theorem EllipticRadicandLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : EllipticRadicandLaws (complexAwayFromLogCut E) (powerAwayFromLogCut E) :=
  let R := complex E
  ⟨R.sq, R.pos, R.mul, R.zero, R.root_sq, R.quarter, R.quarter_inv, R.of_quarter, R.not_quarter,
    R.defined, R.two_ne, R.one_pos, R.root_one, R.neg_pos⟩

/-- `1 + e x ^ r/d`. -/
theorem hasNonzeroDerivativeNear_one_add_pow {E : HeadInterpretation ℂ} {t d e r : ℂ} (hd : d ≠ 0) (he : e ≠ 0) (hr : r ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v r) :
    HasNonzeroDerivativeNear t fun v => 1 + e * (PowerExtension.complexWithHeads E).pow v r * d⁻¹ :=
  ((((HasNonzeroDerivativeNear.var t).pow hr h).const_mul (mul_ne_zero he (inv_ne_zero hd))).const_add 1).congr
    fun v => by
      change 1 + e * v ^ r * d⁻¹ = 1 + e * d⁻¹ * v ^ r
      ring

/-- `1 + d/(e x ^ r)`. -/
theorem hasNonzeroDerivativeNear_one_add_inv_pow {E : HeadInterpretation ℂ} {t d e r : ℂ} (hd : d ≠ 0) (he : e ≠ 0) (hr : r ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v r) :
    HasNonzeroDerivativeNear t fun v => 1 + d * (e * (PowerExtension.complexWithHeads E).pow v r)⁻¹ :=
  (((HasNonzeroDerivativeNear.var t).pow hr h).comp (g := fun w => 1 + d * (e * w)⁻¹)
    (g' := fun w => d * (-e / (e * w) ^ 2)) (h.mono fun v hv => by
      have h1 : e * v ^ r ≠ 0 := mul_ne_zero he ((PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ hv)
      exact ⟨(((((hasDerivAt_id' (v ^ r)).const_mul e).fun_inv h1).const_mul d).const_add 1).congr_deriv
        (by rw [mul_one]), mul_ne_zero hd (div_ne_zero (neg_ne_zero.2 he) (pow_ne_zero 2 h1))⟩)).congr
    fun _ => rfl

/-! ### `(d1 + e1 x)(d2 + e2 x) = d1 d2 (1 + e1 e2 x²/(d1 d2))` for `d2 e1 + d1 e2 = 0` -/

theorem one_add_mul_sq_eq_opposite_linear_factors {d1 e1 d2 e2 : 𝕜} (h : d2 * e1 + d1 * e2 = 0) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0)
    (x : 𝕜) : 1 + e1 * e2 * (d1 * d2)⁻¹ * x ^ 2 =
      (d1 * d2)⁻¹ * ((d1 + e1 * x) * (d2 + e2 * x)) := by
  field_simp
  linear_combination -x * h

/-- The logarithmic derivatives of both sides. -/
theorem logDeriv_one_add_mul_sq_eq_sum_linear {d1 e1 d2 e2 x : 𝕜} (h : d2 * e1 + d1 * e2 = 0) (h1 : d1 ≠ 0)
    (h2 : d2 ≠ 0) (hu : d1 + e1 * x ≠ 0) (hv : d2 + e2 * x ≠ 0) :
    e1 * e2 * (d1 * d2)⁻¹ * (2 * x ^ 1) * (1 + e1 * e2 * (d1 * d2)⁻¹ * x ^ 2)⁻¹ =
      e1 * (d1 + e1 * x)⁻¹ + e2 * (d2 + e2 * x)⁻¹ := by
  rw [one_add_mul_sq_eq_opposite_linear_factors h h1 h2]
  field_simp
  linear_combination -h

theorem hasNonzeroDerivativeNear_conjugate_linear_product {d1 e1 d2 e2 : ℂ} (t : ℂ) (h : d2 * e1 + d1 * e2 = 0) (h1 : d1 ≠ 0)
    (h2 : d2 ≠ 0) (h3 : e1 ≠ 0) :
    HasNonzeroDerivativeNear t fun v => 1 + e1 * e2 * (d1 * d2)⁻¹ * v ^ 2 := by
  have h4 : e2 ≠ 0 := fun h0 => mul_ne_zero h2 h3 (by simpa [h0] using h)
  exact ((HasNonzeroDerivativeNear.sq t).const_mul (mul_ne_zero (mul_ne_zero h3 h4)
    (inv_ne_zero (mul_ne_zero h1 h2)))).const_add 1

end OSR.Toolkit
