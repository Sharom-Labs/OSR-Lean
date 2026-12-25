module

public import OSR.Heads.Derivative
public import OSR.Toolkit.ReductionTwoIntegrals
public import Mathlib.Topology.Separation.CompletelyRegular

@[expose] public section

/-!
# Results `C(x) ∫ H dx` in which `C` contains an arbitrary function

RUBI writes `(a v)^m (b v)^n = C v^(m+n)` with `C = a^(m+n) (b v)^n / (a v)^n`, for any function
`v(x)`.  The result `C(x) ∫ H dx` is right where `C` has the derivative 0.

* Over ℝ `C` is a constant wherever the integrand has a value (`rpow_mul_inv_rpow_eq_div_rpow`),
  whatever `v` is.
* Over ℂ `C` has countably many values at most
  (`cpow_mul_inv_cpow_mem_range`): it is `(b/a)^n` times a power of `exp (2 π i n)`.  It
  can jump from one to another where `v` isn't continuous, and then the rule is false.  If `C` is
  differentiable, it is constant (`hasDerivAt_zero_of_countable`).
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The result `C(x) ∫ H dx`, where `C` has the derivative 0 and `C H` is the integrand. -/
theorem InterpretationLaws.reductionHoldsForAllExponents_of_factor_hasDerivAt_zero {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {x n : String} {cs : List Condition} {F C H : Expr}
    (hnx : n ≠ x) (hn : n ∉ C.varList)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env x v) F) →
        HasDerivAt (fun v => exprValue I P (Function.update env x v) C) 0 t ∧
          TermIsDefined I P (Function.update env x t) H ∧ TermIsDefined I P (Function.update env x t) C ∧
            exprValue I P (Function.update env x t) C * exprValue I P (Function.update env x t) H =
              exprValue I P (Function.update env x t) F) :
    ReductionHoldsForAllExponents I P x cs F (.app2 .mul C (.var n)) [(n, H)] := by
  refine L.one_integral_reduction_holds fun env hc t ht => ?_
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h env hc t ht
  have e : ∀ z v : 𝕜, ∀ k ∈ C.varList,
      Function.update (fun k => if k = n then z else env k) x v k = Function.update env x v k :=
    fun z v k hk => by simp [Function.update_apply, show k ≠ n from fun h => hn (h ▸ hk)]
  have eC : ∀ z v : 𝕜, exprValue I P (Function.update (fun k => if k = n then z else env k) x v) C =
      exprValue I P (Function.update env x v) C := fun z v => by
    rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ C).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ C).1, evalWithPowers_congr I P C (e z v)]
  have dC : ∀ z v : 𝕜, TermIsDefined I P (Function.update (fun k => if k = n then z else env k) x v) C ↔
      TermIsDefined I P (Function.update env x v) C := fun z v => by
    rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ C).2, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ C).2, definedWithPowers_congr I P C (e z v)]
  refine ⟨fun _ => 0, fun v => exprValue I P (Function.update env x v) C, 0, fun v z => ?_,
    hasDerivAt_const _ _, h₁, h₂, fun z => ⟨(dC z t).2 h₃, trivial⟩, by rw [zero_add]; exact h₄⟩
  simp only [exprValue, eC, Function.update_of_ne hnx, ite_true, zero_add]

/-- A differentiable function with countably many values has the derivative 0. -/
theorem hasDerivAt_zero_of_countable {f : ℂ → ℂ} {t : ℂ} {S : Set ℂ} (hS : S.Countable)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ f v) (hm : ∀ᶠ v in 𝓝 t, f v ∈ S) :
    HasDerivAt f 0 t := by
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and hm)
  have hc : ContinuousOn f (Metric.ball t ε) := fun v hv =>
    (h v hv).1.continuousAt.continuousWithinAt
  have hs := hS.isTotallyDisconnected (f '' Metric.ball t ε)
    (by rintro _ ⟨v, hv, rfl⟩; exact (h v hv).2)
    ((convex_ball t ε).isPreconnected.image f hc)
  refine (hasDerivAt_const t (f t)).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds t hε] with v hv
  exact hs ⟨v, hv, rfl⟩ ⟨t, Metric.mem_ball_self hε, rfl⟩

/-- A power with an exponent that is no integer has a value only at a positive base. -/
theorem pos_of_rpow_defined {x p : ℝ} (h : 0 < x ∨ (x ≠ 0 ∧ ∃ k : ℤ, p = k))
    (hp : ¬ ∃ k : ℤ, p = k) : 0 < x :=
  h.resolve_right fun h => hp h.2

/-- `X^m / W^m = (X/W)^m` where both powers have a value. -/
theorem rpow_mul_inv_rpow_eq_div_rpow {X W m : ℝ} (hX : 0 < X ∨ (X ≠ 0 ∧ ∃ k : ℤ, m = k))
    (hW : 0 < W ∨ (W ≠ 0 ∧ ∃ k : ℤ, m = k)) : X ^ m * (W ^ m)⁻¹ = (X / W) ^ m := by
  by_cases hm : ∃ k : ℤ, m = k
  · obtain ⟨k, rfl⟩ := hm
    rw [Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, div_zpow, div_eq_mul_inv]
  · replace hX := hX.resolve_right fun h => hm h.2
    replace hW := hW.resolve_right fun h => hm h.2
    rw [Real.div_rpow hX.le hW.le, div_eq_mul_inv]

/-- `X(x)^m / W(x)^m` has the derivative 0 where `X / W` is constant. -/
theorem hasDerivAt_rpow_mul_inv_rpow {X W : ℝ → ℝ} {m t : ℝ} (c : ℝ)
    (h : ∀ᶠ v in 𝓝 t, (0 < X v ∨ (X v ≠ 0 ∧ ∃ k : ℤ, m = k)) ∧
      (0 < W v ∨ (W v ≠ 0 ∧ ∃ k : ℤ, m = k)) ∧ X v * W t = X t * W v) :
    HasDerivAt (fun v => c * X v ^ m * (W v ^ m)⁻¹) 0 t := by
  have ne : ∀ {x : ℝ}, (0 < x ∨ (x ≠ 0 ∧ ∃ k : ℤ, m = k)) → x ≠ 0 := fun h =>
    h.elim (fun h => h.ne') fun h => h.1
  refine (hasDerivAt_const t (c * (X t / W t) ^ m)).congr_of_eventuallyEq ?_
  filter_upwards [h] with v hv
  rw [mul_assoc, rpow_mul_inv_rpow_eq_div_rpow hv.1 hv.2.1,
    (div_eq_div_iff (ne hv.2.1) (ne h.self_of_nhds.2.1)).2 hv.2.2]

/-- `√(X(x)) / √(W(x))` has the derivative 0 where `X / W` is constant. -/
theorem hasDerivAt_sqrt_mul_inv_sqrt {X W : ℝ → ℝ} {t : ℝ} (c : ℝ)
    (h : ∀ᶠ v in 𝓝 t, 0 < X v ∧ 0 < W v ∧ X v * W t = X t * W v) :
    HasDerivAt (fun v => c * √(X v) * (√(W v))⁻¹) 0 t := by
  simp only [Real.sqrt_eq_rpow]
  exact hasDerivAt_rpow_mul_inv_rpow c (h.mono fun v hv => ⟨.inl hv.1, .inl hv.2.1, hv.2.2⟩)

/-- `X^m / W^m` for `X = r W` is `r^m` times a power of `exp (2 π i m)`. -/
theorem cpow_mul_inv_cpow_mem_range {X W r m : ℂ} (hX : X ≠ 0) (hW : W ≠ 0)
    (h : X = r * W) : X ^ m * (W ^ m)⁻¹ ∈
      Set.range fun j : ℤ => Complex.exp ((Complex.log r + j * (2 * Real.pi * Complex.I)) * m) := by
  have hr : r ≠ 0 := by rintro rfl; exact hX (by rw [h, zero_mul])
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (Complex.log X - Complex.log W) = Complex.exp (Complex.log r) by
      rw [Complex.exp_sub, Complex.exp_log hX, Complex.exp_log hW, Complex.exp_log hr, h,
        mul_div_cancel_right₀ _ hW])
  refine ⟨j, ?_⟩
  change Complex.exp ((Complex.log r + j * (2 * Real.pi * Complex.I)) * m) = _
  rw [Complex.cpow_def_of_ne_zero hX, Complex.cpow_def_of_ne_zero hW, ← Complex.exp_neg,
    ← Complex.exp_add, ← hj]
  congr 1
  ring

/-- `X(x)^m / W(x)^m` over ℂ has the derivative 0 where `X / W` is constant and the quotient of the
powers is differentiable. -/
theorem hasDerivAt_cpow_mul_inv_cpow {X W : ℂ → ℂ} {m t : ℂ} (c : ℂ)
    (h : ∀ᶠ v in 𝓝 t, X v ≠ 0 ∧ W v ≠ 0 ∧ X v * W t = X t * W v)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ (fun v => c * X v ^ m * (W v ^ m)⁻¹) v) :
    HasDerivAt (fun v => c * X v ^ m * (W v ^ m)⁻¹) 0 t := by
  refine hasDerivAt_zero_of_countable (S := (c * ·) '' Set.range fun j : ℤ =>
    Complex.exp ((Complex.log (X t / W t) + j * (2 * Real.pi * Complex.I)) * m))
    ((Set.countable_range _).image _) hd ?_
  filter_upwards [h] with v hv
  refine ⟨_, cpow_mul_inv_cpow_mem_range hv.1 hv.2.1 ?_, (mul_assoc _ _ _).symm⟩
  rw [div_mul_eq_mul_div, eq_div_iff h.self_of_nhds.2.1]
  exact hv.2.2

end OSR.Toolkit
