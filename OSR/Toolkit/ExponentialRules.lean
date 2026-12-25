module

public import OSR.FractionalPower.Functions
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.SquareRootCalc
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.String.Basic
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Rules for `F ^ q(x)`, with and without a substitution

`IsExponentialBase I P F` says that `F` has a logarithm and that its powers are `e ^ (p ln F)`. It follows where
`F ^ q(x)` is defined near a point at which `q` is not constant (`ExponentialBaseLaws.of_deriv`), so a rule need
not ask for `F > 0`. `IsExponentialBase.strict` differentiates `F ^ q(x)`, and `ExponentialBaseLaws.deriv_pow` does so
without asking that `q` varies. `ExponentialBaseLaws.monomial` is for the exponent `a + b (c + d x) ^ n`.

`substitutionHoldsForAllExponents_of_locally_constant_factor` proves a rule `∫ F dx = κ (∫ H dy)[y = g(x)]` from facts at one point, where
the factor `κ` has the derivative `0`, and `reductionHoldsForAllExponents_of_locally_constant_factor` a rule `∫ F dx = κ ∫ H dx`.

`IsRestrictionOffBranchCuts I P F F' es` treats a rule over ℝ and off its branch cuts over ℂ at once: `F'` is the integrand
over ℝ, and `cutAway F es` over ℂ, and where it is defined, each `e ∈ es` has a differentiable logarithm
and all powers (`HasDifferentiableLogarithmAt`). The conditions are read in the ordinary interpretation, so they may contain
logarithms of constants.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

variable (I P) in
/-- `F` has a logarithm, and its powers are `e ^ (p ln F)`. -/
def IsExponentialBase (F : 𝕜) : Prop :=
  I.lnDefined F ∧ ∀ p, P.powDefined F p ∧ P.pow F p = I.exp (I.ln F * p)

theorem IsExponentialBase.pow_ne_zero (C : TrigAndExpLaws I) {F : 𝕜} (h : IsExponentialBase I P F) (p : 𝕜) : P.pow F p ≠ 0 := by
  rw [(h.2 p).2]
  exact C.exp_ne _

theorem IsExponentialBase.add (C : TrigAndExpLaws I) {F : 𝕜} (h : IsExponentialBase I P F) (p q : 𝕜) :
    P.pow F (p + q) = P.pow F p * P.pow F q := by
  rw [(h.2 _).2, (h.2 _).2, (h.2 _).2, mul_add, C.exp_add]

theorem IsExponentialBase.hasDerivAt_pow (C : TrigAndExpLaws I) {F q' t : 𝕜} {q : 𝕜 → 𝕜} (h : IsExponentialBase I P F)
    (hq : HasDerivAt q q' t) :
    HasDerivAt (fun v => P.pow F (q v)) (P.pow F (q t) * (I.ln F * q')) t := by
  simp only [fun p => (h.2 p).2]
  exact hasDerivAt_fun_comp (C.exp _) (hq.const_mul _)

/-- The derivative of `F ^ q(x)` where `F` has a logarithm; `q` may be constant. -/
theorem ExponentialBaseLaws.hasDerivAt_pow_comp (B : ExponentialBaseLaws I P) (C : TrigAndExpLaws I) {F q' t : 𝕜} {q : 𝕜 → 𝕜}
    (hq : HasDerivAt q q' t) (h : ∀ᶠ v in 𝓝 t, P.powDefined F (q v)) :
    HasDerivAt (fun v => P.pow F (q v)) (P.pow F (q t) * (I.ln F * q')) t := by
  rcases B.rigid F q t hq.continuousAt h with hc | hX
  · have h0 : q' = 0 := hq.unique ((hasDerivAt_const t (q t)).congr_of_eventuallyEq hc)
    rw [h0, mul_zero, mul_zero]
    exact (hasDerivAt_const t (P.pow F (q t))).congr_of_eventuallyEq (hc.mono fun v hv => by
      simp only [hv])
  · exact IsExponentialBase.hasDerivAt_pow C hX hq

/-- `(c + d x) ^ n` has the derivative `n d (c + d x) ^ n / (c + d x)`. -/
theorem hasDerivAt_linear_pow_div (K : PowerDerivativeLaws I P) {c d n t : 𝕜} (h : P.powDefined (c + d * t) n) :
    HasDerivAt (fun v => P.pow (c + d * v) n) (n * d * P.pow (c + d * t) n / (c + d * t)) t :=
  K.hasDerivAt_affine_pow_div h

/-- The derivative of a power of a function. -/
theorem hasDerivAt_pow_of_hasDerivAt (K : PowerDerivativeLaws I P) {f : 𝕜 → 𝕜} {f' t p : 𝕜} (hf : HasDerivAt f f' t)
    (hp : P.powDefined (f t) p) :
    HasDerivAt (fun v => P.pow (f v) p) (p * P.pow (f t) p * f' / f t) t := by
  refine ((K.deriv _ _ hp).comp t hf).congr_deriv ?_
  rw [K.pow_sub_one _ (K.ne_zero _ _ hp)]
  ring

/-- `((d + e x) ^ k) ^ m / (d + e x) ^ (k m)` is locally constant. -/
theorem hasDerivAt_pow_pow_div_pow_mul_zero (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) {d e k m t : 𝕜}
    (h1 : P.powDefined (d + e * t) k) (h2 : P.powDefined (P.pow (d + e * t) k) m)
    (h3 : P.powDefined (d + e * t) (k * m)) :
    HasDerivAt (fun v => P.pow (P.pow (d + e * v) k) m * (P.pow (d + e * v) (k * m))⁻¹) 0 t := by
  have h4 := A.ne_zero _ _ h3
  have h5 := K.ne_zero _ _ h1
  have h6 := A.ne_zero _ _ h1
  refine ((hasDerivAt_pow_of_hasDerivAt K (hasDerivAt_linear_pow_div K h1) h2).fun_mul
    ((hasDerivAt_linear_pow_div K h3).fun_inv h4)).congr_deriv ?_
  generalize P.pow (P.pow (d + e * t) k) m = S
  generalize P.pow (d + e * t) (k * m) = R at *
  generalize P.pow (d + e * t) k = V at *
  field_simp
  ring

/-- Over ℝ `(u ^ k) ^ m` has a value and `u ^ (k m)` has none only for negative `u` and even `k`. -/
theorem pos_or_ne_zero_of_pow_pow_defined_real {E : HeadInterpretation ℝ} {u k m : ℝ}
    (h1 : 0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, k = j)
    (h2 : 0 < u ^ k ∨ u ^ k ≠ 0 ∧ ∃ j : ℤ, m = j)
    (h3 : (∀ j : ℤ, ¬(FieldInterpretation.real.withHeadInterpretation E).toInt? (k * 2⁻¹) = some j) ∨
      ∃ j : ℤ, (FieldInterpretation.real.withHeadInterpretation E).toInt? (k * m) = some j) :
    0 < u ∨ u ≠ 0 ∧ ∃ j : ℤ, k * m = j := by
  rcases lt_or_ge 0 u with h | h
  · exact .inl h
  obtain ⟨h0, k, rfl⟩ := h1.resolve_left h.not_gt
  refine .inr ⟨h0, ?_⟩
  rcases h3 with h3 | ⟨j, h3⟩
  · rcases h2 with h2 | ⟨-, j, rfl⟩
    · rw [Real.rpow_intCast] at h2
      rcases Int.even_or_odd k with ⟨j, rfl⟩ | hk
      · exact absurd (((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by push_cast; ring)) (h3 j)
      · exact absurd h2 (hk.zpow_neg (lt_of_le_of_ne h h0)).not_gt
    · exact ⟨k * j, by push_cast; ring⟩
  · exact ⟨j, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).1 h3⟩

/-- `F` has a logarithm where `F ^ (a + b (c + d x) ^ n)` is defined. -/
theorem ExponentialBaseLaws.monomial (B : ExponentialBaseLaws I P) (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    {F a b c d n t : 𝕜} (hb : b ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0)
    (h1 : P.powDefined (c + d * t) n)
    (h2 : ∀ᶠ v in 𝓝 t, P.powDefined F (a + b * P.pow (c + d * v) n)) : IsExponentialBase I P F :=
  B.lnDefined_of_exponent_deriv_ne_zero (((hasDerivAt_linear_pow_div K h1).const_mul b).const_add a)
    (mul_ne_zero hb (div_ne_zero (mul_ne_zero (mul_ne_zero hn hd) (A.ne_zero _ _ h1))
      (K.ne_zero _ _ h1))) h2

end

section

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem hasStrictDerivAt_interpretation_exp (C : TrigAndExpLaws I) (u : 𝕜) : HasStrictDerivAt I.exp (I.exp u) u :=
  hasStrictDerivAt_of_hasDerivAt_of_continuousAt (.of_forall C.exp) (C.exp u).continuousAt

theorem IsExponentialBase.hasStrictDerivAt_pow (C : TrigAndExpLaws I) {F q' t : 𝕜} {q : 𝕜 → 𝕜} (h : IsExponentialBase I P F)
    (hq : HasStrictDerivAt q q' t) :
    HasStrictDerivAt (fun v => P.pow F (q v)) (P.pow F (q t) * (I.ln F * q')) t := by
  simp only [fun p => (h.2 p).2]
  exact (hasStrictDerivAt_interpretation_exp C _).comp t (hq.const_mul _)

/-- `F ^ p` for `F` with a logarithm, applied to another power. -/
theorem hasStrictDerivAt_powerExtension_comp (K : PowerDerivativeLaws I P) {f : 𝕜 → 𝕜} {f' t p : 𝕜} (hf : HasStrictDerivAt f f' t)
    (hp : P.powDefined (f t) p) :
    HasStrictDerivAt (fun v => P.pow (f v) p) (p * P.pow (f t) p * f' / f t) t := by
  refine ((K.hasStrictDerivAt hp).comp t hf).congr_deriv ?_
  rw [K.pow_sub_one _ (K.ne_zero _ _ hp)]
  ring

theorem hasStrictDerivAt_root_of_eventually_defined (Q : SquareRootLaws I) {f : 𝕜 → 𝕜} {f' t : 𝕜}
    (hd : ∀ᶠ v in 𝓝 t, I.rootDefined (f v) 2 ∧ f v ≠ 0) (hf : HasStrictDerivAt f f' t)
    (hf0 : f' ≠ 0) :
    HasStrictDerivAt (fun v => I.root (f v) 2) (f' * 2⁻¹ * (I.root (f t) 2)⁻¹) t := by
  have h1 : ∀ᶠ u in 𝓝 (f t), I.rootDefined u 2 ∧ u ≠ 0 := by
    rw [← hf.map_nhds_eq hf0]
    exact hd
  have h2 := hd.self_of_nhds
  have hr : I.root (f t) 2 ≠ 0 := fun h => h2.2 (by rw [← Q.sq _ h2.1, h]; ring)
  have h3 : HasStrictDerivAt (fun u => I.root u 2) (2⁻¹ * (I.root (f t) 2)⁻¹) (f t) :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt (f' := fun u => 2⁻¹ * (I.root u 2)⁻¹)
      (h1.mono fun u hu => Q.deriv u hu.1 hu.2)
      (continuousAt_const.mul ((Q.deriv _ h2.1 h2.2).continuousAt.inv₀ hr))
  exact (h3.comp t hf).congr_deriv (by ring)

variable {x N : String} {cs : List Condition} {F H g κe : Expr}

/-- `∫ F dx = κ (∫ H dy)[y = g]`, from facts near one point: `κ` has the derivative `0`, and
`F = κ H(g) g'`. -/
theorem substitutionHoldsForAllExponents_of_locally_constant_factor (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) → ∃ (κ y : 𝕜 → 𝕜) (y' : 𝕜),
        HasStrictDerivAt y y' t ∧ y' ≠ 0 ∧ HasDerivAt κ 0 t ∧
        evalWithPowers I P (Function.update env x t) F =
          κ t * (evalWithPowers I P (Function.update env x (y t)) H * y') ∧
        ∀ᶠ v in 𝓝 t, (DefinedWithPowers I P (Function.update env x v) g ∧
          evalWithPowers I P (Function.update env x v) g = y v) ∧
          DefinedWithPowers I P (Function.update env x (y v)) H ∧
          ∀ w, DefinedWithPowers I P (Function.update (Function.update env x v) N w) κe ∧
            evalWithPowers I P (Function.update (Function.update env x v) N w) κe = κ v) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF
  obtain ⟨κ, y, y', hy, h0, hκ, hFt, h⟩ := h env hcs t hF
  have hat : ∀ᶠ v in 𝓝 t, substitutedValueAtWithPowers I P env [(N, g)] x N v = y v := h.mono fun v hv => by
    simpa [substitutedValueAtWithPowers] using hv.1.2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (N, H) := by simpa using hi
    refine ⟨h.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact hv.1.1
    · rw [hat.self_of_nhds, ← hy.map_nhds_eq h0]
      exact h.mono fun v hv => hv.2.1
  · have hE : ∀ v, assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] [(N, g)] Φ x v =
        Function.update (Function.update env x v) N (Φ N (substitutedValueAtWithPowers I P env [(N, g)] x N v)) := by
      intro v
      funext m
      by_cases h1 : m = N
      · subst h1
        simp [assignmentWithSubstitutedIntegralValuesWithPowers, hN]
      · by_cases h2 : m = x
        · subst h2
          simp [assignmentWithSubstitutedIntegralValuesWithPowers, h1]
        · simp [assignmentWithSubstitutedIntegralValuesWithPowers, h1, h2]
    have hΦ := hΦ (N, H) (by simp)
    rw [hat.self_of_nhds] at hΦ
    refine ⟨h.mono fun v hv => ?_, ?_⟩
    · rw [show [(N, H)].map (·.1) = [N] from rfl, hE]
      exact ⟨(hv.2.2 _).1, trivial⟩
    · refine ((hκ.fun_mul (hΦ.comp t hy.hasDerivAt)).congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [hFt]
        ring
      · filter_upwards [h, hat] with v hv hv'
        rw [show [(N, H)].map (·.1) = [N] from rfl, hE]
        simp only [evalWithPowers, (hv.2.2 _).2, Function.update_self, hv', Function.comp]

/-- `∫ F dx = κ ∫ H dx`, from facts near one point: `κ` has the derivative `0`, and `F = κ H`. -/
theorem reductionHoldsForAllExponents_of_locally_constant_factor (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) → ∃ κ : 𝕜 → 𝕜,
        HasDerivAt κ 0 t ∧ evalWithPowers I P (Function.update env x t) F =
          κ t * evalWithPowers I P (Function.update env x t) H ∧
        ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) H ∧
          ∀ w, DefinedWithPowers I P (Function.update (Function.update env x v) N w) κe ∧
            evalWithPowers I P (Function.update (Function.update env x v) N w) κe = κ v) :
    ReductionHoldsForAllExponents I P x cs F (.app2 .mul κe (.var N)) [(N, H)] := by
  intro env hcs t hF
  obtain ⟨κ, hκ, hFt, h⟩ := h env hcs t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (N, H) := by simpa using hi
    exact h.mono fun v hv => hv.1
  · have hE : ∀ v, assignmentWithIntegralValues env [N] Φ x v = Function.update (Function.update env x v) N (Φ N v) := by
      intro v
      funext m
      by_cases h1 : m = N
      · subst h1
        simp [assignmentWithIntegralValues, hN]
      · by_cases h2 : m = x
        · subst h2
          simp [assignmentWithIntegralValues, h1]
        · simp [assignmentWithIntegralValues, h1, h2]
    have hΦ := hΦ (N, H) (by simp)
    refine ⟨h.mono fun v hv => ?_, ?_⟩
    · rw [show [(N, H)].map (·.1) = [N] from rfl, hE]
      exact ⟨(hv.2 _).1, trivial⟩
    · refine ((hκ.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq ?_
      · rw [hFt]
        ring
      · filter_upwards [h] with v hv
        rw [show [(N, H)].map (·.1) = [N] from rfl, hE]
        simp only [evalWithPowers, (hv.2 _).2, Function.update_self]

/-! ### Logarithms off their branch cut -/

variable (I P) in
/-- `u` has a logarithm that is differentiable at `u`, and all powers. -/
structure HasDifferentiableLogarithmAt (u : 𝕜) : Prop where
  hasExp : IsExponentialBase I P u
  exp_ln : I.exp (I.ln u) = u
  strict : HasStrictDerivAt I.ln u⁻¹ u

theorem HasDifferentiableLogarithmAt.real {E : HeadInterpretation ℝ} {u : ℝ} (h : 0 < u) :
    HasDifferentiableLogarithmAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) u :=
  ⟨⟨h, fun p => ⟨.inl h, Real.rpow_def_of_pos h p⟩⟩, Real.exp_log h,
    Real.hasStrictDerivAt_log h.ne'⟩

theorem HasDifferentiableLogarithmAt.complex {E : HeadInterpretation ℂ} {u : ℂ} (h : u ∈ Complex.slitPlane) :
    HasDifferentiableLogarithmAt (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) u :=
  have h0 := Complex.slitPlane_ne_zero h
  ⟨⟨h0, fun p => ⟨.inl h, Complex.cpow_def_of_ne_zero h0 p⟩⟩, Complex.exp_log h0,
    Complex.hasStrictDerivAt_log h⟩

theorem HasDifferentiableLogarithmAt.ne_zero (C : TrigAndExpLaws I) {u : 𝕜} (h : HasDifferentiableLogarithmAt I P u) : u ≠ 0 := by
  rw [← h.exp_ln]
  exact C.exp_ne _

/-- The inverse of a function. -/
theorem hasStrictDerivAt_inv_of_ne_zero {f : 𝕜 → 𝕜} {f' t : 𝕜} (hf : HasStrictDerivAt f f' t) (h : f t ≠ 0) :
    HasStrictDerivAt (fun v => (f v)⁻¹) (-f' / f t ^ 2) t :=
  ((hasStrictDerivAt_inv h).comp t hf).congr_deriv (by ring)

/-- The logarithm of a function. -/
theorem HasDifferentiableLogarithmAt.comp {f : 𝕜 → 𝕜} {f' t : 𝕜} (hf : HasStrictDerivAt f f' t) (h : HasDifferentiableLogarithmAt I P (f t)) :
    HasStrictDerivAt (fun v => I.ln (f v)) (f' / f t) t :=
  (h.strict.comp t hf).congr_deriv (by ring)

/-- The derivative of `ln (c (d + e x)^n)`. -/
theorem hasStrictDerivAt_ln_const_mul_linear_pow (K : PowerDerivativeLaws I P) (C : TrigAndExpLaws I) {c d e n t : 𝕜}
    (h : P.powDefined (d + e * t) n) (hW : HasDifferentiableLogarithmAt I P (c * P.pow (d + e * t) n)) :
    HasStrictDerivAt (fun v => I.ln (c * P.pow (d + e * v) n)) (n * e / (d + e * t)) t := by
  refine (HasDifferentiableLogarithmAt.comp ((hasStrictDerivAt_powerExtension_comp K (hasStrictDerivAt_affine d e t) h).const_mul c) hW).congr_deriv ?_
  have h0 := hW.ne_zero C
  have h1 := left_ne_zero_of_mul h0
  have h2 := right_ne_zero_of_mul h0
  have h3 := K.ne_zero _ _ h
  field_simp

variable (I P) in
/-- `F'` is `F` where every `e ∈ es` has a differentiable logarithm. -/
structure IsRestrictionOffBranchCuts (F F' : Expr) (es : List Expr) : Prop where
  val : ∀ env, evalWithPowers I P env F' = evalWithPowers I P env F
  dom : ∀ env, DefinedWithPowers I P env F' → DefinedWithPowers I P env F ∧ ∀ e ∈ es, HasDifferentiableLogarithmAt I P (evalWithPowers I P env e)

theorem IsRestrictionOffBranchCuts.complex (E : HeadInterpretation ℂ) (F : Expr) (es : List Expr) :
    IsRestrictionOffBranchCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) F (undefinedOnBranchCutsOf F es) es :=
  ⟨fun _ => evalWithPowers_undefinedOnBranchCutsOf F es, fun _ h =>
    have h := (definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 h
    ⟨h.1, fun e he => .complex (h.2 e he).2⟩⟩

theorem IsRestrictionOffBranchCuts.undefinedOnBranchCutsOf_real (E : HeadInterpretation ℝ) (F : Expr) (es : List Expr) :
    IsRestrictionOffBranchCuts (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) F (undefinedOnBranchCutsOf F es) es :=
  ⟨fun _ => evalWithPowers_undefinedOnBranchCutsOf F es, fun _ h =>
    have h := (definedWithPowers_undefinedOnBranchCutsOf_real F es).1 h
    ⟨h.1, fun e he => .real (h.2 e he).2⟩⟩

/-- Over ℝ, where the integrand has the logarithm of every `e ∈ es`. -/
theorem IsRestrictionOffBranchCuts.real (E : HeadInterpretation ℝ) {F : Expr} {es : List Expr}
    (h : ∀ env, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env F →
      ∀ e ∈ es, 0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e) :
    IsRestrictionOffBranchCuts (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) F F es :=
  ⟨fun _ => rfl, fun env hF => ⟨hF, fun e he => .real (h env hF e he)⟩⟩

theorem IsRestrictionOffBranchCuts.eventually_defined_and_hasDifferentiableLogarithmAt {F F' : Expr} {es : List Expr} (O : IsRestrictionOffBranchCuts I P F F' es)
    {env : String → 𝕜} {t : 𝕜} (h : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F') :
    ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F ∧
      ∀ e ∈ es, HasDifferentiableLogarithmAt I P (evalWithPowers I P (Function.update env x v) e) :=
  h.mono fun _ h => O.dom _ h

end

end OSR.Toolkit
