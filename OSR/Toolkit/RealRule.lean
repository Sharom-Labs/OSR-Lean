module

public import OSR.Toolkit.TrigSubstitution
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.Functions
import OSR.Toolkit.LocalFactor

@[expose] public section

/-!
# Substitution rules over ℝ, one point at a time

`substitutionHoldsForAllExponents_of_constant_factor` is for a rule whose factor is a constant `C`, although Rubi writes it
as a function of `x`. The other lemmas turn the parts of a rule over ℝ into statements about
Mathlib's functions, for `simp only`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- `∫ F dx = κ (∫ H dy)[y = g]`, if `κ` has the value `C` where `F` is defined. -/
theorem substitutionHoldsForAllExponents_of_constant_factor {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {x N : String} {cs : List Condition} {F H g κe : Expr} (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ (C : 𝕜) (y : 𝕜 → 𝕜), ∀ v : 𝕜,
      DefinedWithPowers I P (Function.update env x v) F →
        (DefinedWithPowers I P (Function.update env x v) g ∧ evalWithPowers I P (Function.update env x v) g = y v) ∧
        (∀ E, AssignmentsAgreeExceptAt env E x N → E x = v → DefinedWithPowers I P E κe ∧ evalWithPowers I P E κe = C) ∧
        DefinedWithPowers I P (Function.update env x (y v)) H ∧
        ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧ evalWithPowers I P (Function.update env x v) F =
          C * (evalWithPowers I P (Function.update env x (y v)) H * y')) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] :=
  substitutionHoldsForAllExponents_of_locally_constant_factor hN fun env hc =>
    let ⟨C, y, h⟩ := h env hc
    ⟨fun _ => C, y, fun _ hF => ⟨.of_forall fun _ => rfl, hF.mono h⟩⟩

/-- `substitutionHoldsForAllExponents_of_constant_factor` with `F` defined near the point. -/
theorem substitutionHoldsForAllExponents_of_constant_factor_near {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    {x N : String} {cs : List Condition} {F H g κe : Expr} (hN : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ (C : 𝕜) (y : 𝕜 → 𝕜), ∀ v : 𝕜,
      (∀ᶠ w in 𝓝 v, DefinedWithPowers I P (Function.update env x w) F) →
        (DefinedWithPowers I P (Function.update env x v) g ∧ evalWithPowers I P (Function.update env x v) g = y v) ∧
        (∀ E, AssignmentsAgreeExceptAt env E x N → E x = v → DefinedWithPowers I P E κe ∧ evalWithPowers I P E κe = C) ∧
        DefinedWithPowers I P (Function.update env x (y v)) H ∧
        ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧ evalWithPowers I P (Function.update env x v) F =
          C * (evalWithPowers I P (Function.update env x (y v)) H * y')) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] :=
  substitutionHoldsForAllExponents_of_locally_constant_factor hN fun env hc =>
    let ⟨C, y, h⟩ := h env hc
    ⟨fun _ => C, y, fun _ hF => ⟨.of_forall fun _ => rfl, hF.eventually_nhds.mono h⟩⟩

/-- `∫ F dx = κ (∫ H dy)[y = g]`, if `κ` has the value `C |x| / x` where `F` is defined. -/
theorem substitutionHoldsForAllExponents_of_sign_factor {x N : String} {cs : List Condition} {F H g κe : Expr} (hN : N ≠ x)
    (h : ∀ env : String → ℝ, (∀ c ∈ cs, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) →
      ∃ (C : ℝ) (y : ℝ → ℝ), ∀ v : ℝ,
      (∀ᶠ w in 𝓝 v, DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env x w) F) → v ≠ 0 ∧
        (DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env x v) g ∧
          evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env x v) g = y v) ∧
        (∀ E, AssignmentsAgreeExceptAt env E x N → E x = v → DefinedWithPowers FieldInterpretation.real PowerExtension.real E κe ∧
          evalWithPowers FieldInterpretation.real PowerExtension.real E κe = C * (|v| * v⁻¹)) ∧
        DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env x (y v)) H ∧
        ∃ y', HasStrictDerivAt y y' v ∧ y' ≠ 0 ∧
          evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env x v) F =
            C * (|v| * v⁻¹) *
              (evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env x (y v)) H * y')) :
    SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real x cs F (.app2 .mul κe (.var N)) [(N, H)]
      [(N, g)] :=
  substitutionHoldsForAllExponents_of_locally_constant_factor hN fun env hc =>
    let ⟨C, y, h⟩ := h env hc
    ⟨fun v => C * (|v| * v⁻¹), y, fun t hF => ⟨by
      have h₀ := (h t hF).1
      rcases lt_or_gt_of_ne h₀ with h₁ | h₁
      · filter_upwards [Iio_mem_nhds h₁] with v (hv : v < 0)
        rw [abs_of_neg hv, abs_of_neg h₁, neg_mul, neg_mul, mul_inv_cancel₀ hv.ne,
          mul_inv_cancel₀ h₀]
      · filter_upwards [Ioi_mem_nhds h₁] with v (hv : 0 < v)
        rw [abs_of_pos hv, abs_of_pos h₁, mul_inv_cancel₀ hv.ne', mul_inv_cancel₀ h₀],
      hF.eventually_nhds.mono fun v hv => (h v hv).2⟩⟩

namespace RealRule

variable {A : String → ℝ} {e : Expr}

theorem definedWithPowers_real_inv_iff : DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.pow e (.int (-1))) ↔
    DefinedWithPowers FieldInterpretation.real PowerExtension.real A e ∧ evalWithPowers FieldInterpretation.real PowerExtension.real A e ≠ 0 := by
  constructor
  · rintro ⟨h, -, ⟨-, n, h₁, h₂⟩ | h₁⟩
    · refine ⟨h, h₂ ?_⟩
      have := (FieldInterpretation.real.toInt?_eq _ _).1 h₁
      have : ((-1 : ℤ) : ℝ) = n := this
      rw [← Int.cast_injective this]; decide
    · exact ⟨h, PowerDerivativeLaws.real.ne_zero _ _ h₁⟩
  · exact fun ⟨h, h₀⟩ => ⟨h, trivial, .inr (PowerDerivativeLaws.real.int_defined _ _ h₀)⟩

theorem definedWithPowers_real_sq_iff : DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.pow e (.int 2)) ↔
    DefinedWithPowers FieldInterpretation.real PowerExtension.real A e :=
  ⟨fun h => h.1, fun h => ⟨h, trivial, .inl ⟨rfl, 2, (FieldInterpretation.real.toInt?_eq _ _).2 rfl,
    fun h => absurd h (by decide)⟩⟩⟩

theorem definedWithPowers_real_sqrt_iff : DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app2 .root e (.int 2)) ↔
    DefinedWithPowers FieldInterpretation.real PowerExtension.real A e ∧ 0 ≤ evalWithPowers FieldInterpretation.real PowerExtension.real A e := by
  have : FieldInterpretation.real.rootDefined (evalWithPowers FieldInterpretation.real PowerExtension.real A e) ((2 : ℤ) : ℝ) ↔ _ :=
    and_iff_right ((FieldInterpretation.real.toInt?_eq _ 2).2 rfl)
  exact ⟨fun h => ⟨h.1, this.1 h.2.2⟩, fun h => ⟨h.1, trivial, this.2 h.2⟩⟩

theorem definedWithPowers_real_pow_iff {p : Expr} (hp : p.closed = false) :
    DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.pow e p) ↔ DefinedWithPowers FieldInterpretation.real PowerExtension.real A e ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A p ∧
        (0 < evalWithPowers FieldInterpretation.real PowerExtension.real A e ∨ evalWithPowers FieldInterpretation.real PowerExtension.real A e ≠ 0 ∧
          ∃ k : ℤ, evalWithPowers FieldInterpretation.real PowerExtension.real A p = k) := by
  refine ⟨fun h => ⟨h.1, h.2.1, h.2.2.resolve_left fun h => ?_⟩, fun h => ⟨h.1, h.2.1, .inr h.2.2⟩⟩
  rw [hp] at h
  exact absurd h.1 (by decide)

theorem definedWithPowers_real_var_iff (n : String) : DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.var n) ↔ True := Iff.rfl

theorem definedWithPowers_real_int_iff (k : ℤ) : DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.int k) ↔ True := Iff.rfl

theorem definedWithPowers_real_binary_iff (a b : Expr) :
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app2 .add a b) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧ DefinedWithPowers FieldInterpretation.real PowerExtension.real A b) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app2 .mul a b) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧ DefinedWithPowers FieldInterpretation.real PowerExtension.real A b) :=
  ⟨Iff.rfl, Iff.rfl⟩

theorem definedWithPowers_real_nat_pow_iff {k : ℤ} (hk : 0 ≤ k) (a : Expr) :
    DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.pow a (.int k)) ↔ DefinedWithPowers FieldInterpretation.real PowerExtension.real A a :=
  ⟨fun h => h.1, fun h => ⟨h, trivial, .inl ⟨rfl, k, (FieldInterpretation.real.toInt?_eq _ _).2 rfl,
    fun h => absurd h (by omega)⟩⟩⟩

theorem definedWithPowers_pow_iff_of_not_int {p : Expr} (hp : ¬ ∃ k : ℤ, evalWithPowers FieldInterpretation.real PowerExtension.real A p = k)
    (hd : DefinedWithPowers FieldInterpretation.real PowerExtension.real A p) (a : Expr) :
    DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.pow a p) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧ 0 < evalWithPowers FieldInterpretation.real PowerExtension.real A a := by
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, hd, .inr (.inl h.2)⟩⟩
  rcases h.2.2 with ⟨-, n, h, -⟩ | h | ⟨-, h⟩
  · exact absurd ⟨n, (FieldInterpretation.real.toInt?_eq _ _).1 h⟩ hp
  · exact h
  · exact absurd h hp

theorem quarter_not_int {k : ℤ} (hk : k = 1 ∨ k = 3) : ¬ ∃ j : ℤ, (k : ℝ) * 4⁻¹ = j := by
  rintro ⟨j, h⟩
  have : k = j * 4 := by
    have : (k : ℝ) = j * 4 := by rw [← h]; ring
    exact_mod_cast this
  omega

theorem definedWithPowers_real_quarter_pow_iff {k : ℤ} (hk : k = 1 ∨ k = 3) (a : Expr) :
    DefinedWithPowers FieldInterpretation.real PowerExtension.real A
        (.pow a (.app2 .mul (.int k) (.pow (.int 4) (.int (-1))))) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧ 0 < evalWithPowers FieldInterpretation.real PowerExtension.real A a := by
  refine definedWithPowers_pow_iff_of_not_int (p := .app2 .mul (.int k) (.pow (.int 4) (.int (-1)))) (fun ⟨j, h⟩ => quarter_not_int hk ⟨j, ?_⟩) 
    (show _ ∧ DefinedWithPowers _ _ A (.pow (.int 4) (.int (-1))) from
      ⟨trivial, definedWithPowers_real_inv_iff.2 ⟨trivial, show ((4 : ℤ) : ℝ) ≠ 0 by norm_num⟩⟩) a
  rw [← h, ← Real.rpow_neg_one]
  simp [evalWithPowers, PowerExtension.real]

/-- Where the functions of a rule are defined, for `simp only`. -/
theorem definedWithPowers_real_unary_iff (a : Expr) :
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .exp a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .sin a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .cos a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .arctan a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .sinh a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .cosh a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .arcsinh a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .arccosh a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧ 1 ≤ evalWithPowers FieldInterpretation.real PowerExtension.real A a) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .arcsin a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧
        -1 ≤ evalWithPowers FieldInterpretation.real PowerExtension.real A a ∧ evalWithPowers FieldInterpretation.real PowerExtension.real A a ≤ 1) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .arccos a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧
        -1 ≤ evalWithPowers FieldInterpretation.real PowerExtension.real A a ∧ evalWithPowers FieldInterpretation.real PowerExtension.real A a ≤ 1) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .arctanh a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧
        -1 < evalWithPowers FieldInterpretation.real PowerExtension.real A a ∧ evalWithPowers FieldInterpretation.real PowerExtension.real A a < 1) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, and_iff_left trivial, and_iff_left trivial, and_iff_left trivial,
    and_iff_left trivial, Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- `csc`, `sec`, `cot`, and `tan` over ℝ. -/
theorem definedWithPowers_real_trig_ratio_iff (a : Expr) :
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .csc a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧
        Real.sin (evalWithPowers FieldInterpretation.real PowerExtension.real A a) ≠ 0) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .cot a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧
        Real.sin (evalWithPowers FieldInterpretation.real PowerExtension.real A a) ≠ 0) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .sec a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧
        Real.cos (evalWithPowers FieldInterpretation.real PowerExtension.real A a) ≠ 0) ∧
    (DefinedWithPowers FieldInterpretation.real PowerExtension.real A (.app1 .tan a) ↔
      DefinedWithPowers FieldInterpretation.real PowerExtension.real A a ∧
        Real.cos (evalWithPowers FieldInterpretation.real PowerExtension.real A a) ≠ 0) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem real_interpretation_trig_ratio_values (u : ℝ) :
    FieldInterpretation.real.fn .csc u = (Real.sin u)⁻¹ ∧ FieldInterpretation.real.fn .sec u = (Real.cos u)⁻¹ ∧
    FieldInterpretation.real.fn .cot u = Real.cos u * (Real.sin u)⁻¹ ∧
    FieldInterpretation.real.tan u = Real.sin u * (Real.cos u)⁻¹ :=
  ⟨one_div _, one_div _, Real.cot_eq_cos_div_sin u, Real.tan_eq_sin_div_cos u⟩

/-- The operations of a rule, for `simp only` after `evalWithPowers`. -/
theorem real_interpretation_function_values (u : ℝ) :
    FieldInterpretation.real.root u 2 = √u ∧ u ^ (-1 : ℝ) = u⁻¹ ∧
    u ^ (2 : ℝ) = u ^ 2 ∧ FieldInterpretation.real.exp u = Real.exp u ∧ FieldInterpretation.real.sin u = Real.sin u ∧
    FieldInterpretation.real.cos u = Real.cos u ∧ FieldInterpretation.real.arctan u = Real.arctan u ∧
    FieldInterpretation.real.fn .sinh u = Real.sinh u ∧ FieldInterpretation.real.fn .cosh u = Real.cosh u ∧
    FieldInterpretation.real.fn .arcsinh u = Real.arsinh u ∧ FieldInterpretation.real.fn .arccosh u = Real.arcosh u ∧
    FieldInterpretation.real.fn .arcsin u = Real.arcsin u ∧ FieldInterpretation.real.fn .arccos u = Real.arccos u ∧
    FieldInterpretation.real.fn .arctanh u = Real.artanh u :=
  ⟨rfl, Real.rpow_neg_one u, Real.rpow_two u, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl⟩

theorem real_extension_pow_eq_rpow (u p : ℝ) : PowerExtension.real.pow u p = u ^ p := rfl

/-- Integer literals. -/
theorem small_int_casts_real : ((1 : ℤ) : ℝ) = 1 ∧ ((-1 : ℤ) : ℝ) = -1 ∧ ((2 : ℤ) : ℝ) = 2 ∧
    ((3 : ℤ) : ℝ) = 3 ∧ ((4 : ℤ) : ℝ) = 4 := by norm_num

/-- `exp (n artanh w) = ((1 + w) / (1 - w)) ^ (n / 2)`. -/
theorem exp_artanh {w : ℝ} (h₁ : -1 < w) (h₂ : w < 1) (n : ℝ) :
    Real.exp (n * Real.artanh w) = (1 + w) ^ (n * 2⁻¹) * ((1 - w) ^ (n * 2⁻¹))⁻¹ := by
  have a : 0 < 1 + w := by linarith
  have b : 0 < 1 - w := by linarith
  rw [Real.artanh_eq_half_log ⟨h₁.le, h₂.le⟩, Real.log_div a.ne' b.ne', Real.rpow_def_of_pos a,
    Real.rpow_def_of_pos b, ← Real.exp_neg, ← Real.exp_add]
  congr 1; ring

theorem inv_rpow_add_two {v : ℝ} (hv : 0 < v) (m : ℝ) :
    v⁻¹ ^ (m + 2) = (v ^ m)⁻¹ * (v ^ 2)⁻¹ := by
  rw [Real.inv_rpow hv.le, Real.rpow_add hv, mul_inv, Real.rpow_two]

theorem rpow_mul_inv_rpow {v : ℝ} (hv : 0 < v) (m : ℝ) : v ^ m * v⁻¹ ^ m = 1 := by
  rw [Real.inv_rpow hv.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hv m).ne']

theorem not_exists_int_of_nint_condition {e : Expr} (h : ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real A (.nint e)) :
    ¬ ∃ k : ℤ, evalWithPowers FieldInterpretation.real PowerExtension.real A e = k :=
  fun ⟨k, hk⟩ => h.2 ⟨k, (FieldInterpretation.real.toInt?_eq _ _).2 hk⟩

theorem exists_int_eval_eq_of_condition {e : Expr} (h : ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real A (.int e)) :
    ∃ k : ℤ, evalWithPowers FieldInterpretation.real PowerExtension.real A e = k :=
  let ⟨k, hk⟩ := h.2; ⟨k, (FieldInterpretation.real.toInt?_eq _ _).1 hk⟩

/-- `(c u) ^ p = c ^ p u ^ p`, if `u > 0`, and `p` is an integer or `c > 0`. -/
theorem mul_rpow_of_int_or_pos {c u p : ℝ} (h : (∃ k : ℤ, p = k) ∨ 0 < c) (hu : 0 < u) :
    (c * u) ^ p = c ^ p * u ^ p := by
  rcases h with ⟨k, rfl⟩ | h
  · simp only [Real.rpow_intCast, mul_zpow]
  · exact Real.mul_rpow h.le hu.le

theorem pos_or_ne_zero_and_int {c p : ℝ} (h : (∃ k : ℤ, p = k) ∨ 0 < c) (hc : c ≠ 0) :
    0 < c ∨ c ≠ 0 ∧ ∃ k : ℤ, p = k := h.symm.imp_right fun h => ⟨hc, h⟩

theorem rpow_ne_zero {c p : ℝ} (h : (∃ k : ℤ, p = k) ∨ 0 < c) (hc : c ≠ 0) : c ^ p ≠ 0 :=
  PowerAlgebraLaws.real.ne_zero _ _ (pos_or_ne_zero_and_int h hc)

/-- A power with an exponent that is not an integer has a positive base. -/
theorem pos_of_not_int {u p : ℝ} (h : ¬ ∃ k : ℤ, p = k) (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    0 < u := hu.resolve_right fun h' => h h'.2

theorem mul_rpow_of_int_exponent {c u p : ℝ} (h : ∃ k : ℤ, p = k) : (c * u) ^ p = c ^ p * u ^ p := by
  obtain ⟨k, rfl⟩ := h
  simp only [Real.rpow_intCast, mul_zpow]

theorem mul_rpow {u v p : ℝ} (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k)
    (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (0 < u * v ∨ u * v ≠ 0 ∧ ∃ k : ℤ, p = k) ∧ (u * v) ^ p = u ^ p * v ^ p := by
  have hu₀ : u ≠ 0 := hu.elim (fun h => h.ne') fun h => h.1
  have hv₀ : v ≠ 0 := hv.elim (fun h => h.ne') fun h => h.1
  by_cases h : ∃ k : ℤ, p = k
  · exact ⟨.inr ⟨mul_ne_zero hu₀ hv₀, h⟩, mul_rpow_of_int_exponent h⟩
  · have h₁ := hu.resolve_right fun h' => h h'.2
    have h₂ := hv.resolve_right fun h' => h h'.2
    exact ⟨.inl (mul_pos h₁ h₂), Real.mul_rpow h₁.le h₂.le⟩

theorem sqrt_rpow {u : ℝ} (hu : 0 < u) (p : ℝ) : √u ^ (2 * p + 1) = u ^ p * √u := by
  rw [Real.rpow_add (Real.sqrt_pos.2 hu), Real.rpow_one, Real.rpow_mul (Real.sqrt_nonneg u),
    Real.rpow_two, Real.sq_sqrt hu.le]

theorem const_mul_lt_of_eventually_le {c r v : ℝ} (hc : c ≠ 0) (h : ∀ᶠ w in 𝓝 v, c * w ≤ r) : c * v < r := by
  have h₁ : ∀ᶠ z in 𝓝 (c * v), z ≤ r := by
    rw [← show (𝓝 v).map (c * ·) = 𝓝 (c * v) from (Homeomorph.mulLeft₀ c hc).map_nhds_eq v]
    exact h
  have h₂ : c * v ∈ interior (Set.Iic r) := mem_interior_iff_mem_nhds.2 h₁
  rwa [interior_Iic] at h₂

theorem lt_const_mul_of_eventually_le {c r v : ℝ} (hc : c ≠ 0) (h : ∀ᶠ w in 𝓝 v, r ≤ c * w) : r < c * v := by
  have h₁ : ∀ᶠ z in 𝓝 (c * v), r ≤ z := by
    rw [← show (𝓝 v).map (c * ·) = 𝓝 (c * v) from (Homeomorph.mulLeft₀ c hc).map_nhds_eq v]
    exact h
  have h₂ : c * v ∈ interior (Set.Ici r) := mem_interior_iff_mem_nhds.2 h₁
  rwa [interior_Ici] at h₂

theorem not_int_of_add_half_int {p : ℝ} (h : ∃ k : ℤ, p + 2⁻¹ = k) : ¬ ∃ k : ℤ, p = k := by
  rintro ⟨j, rfl⟩
  obtain ⟨k, h⟩ := h
  have : 2 * j + 1 = 2 * k := by
    have : 2 * (j : ℝ) + 1 = 2 * k := by rw [← h]; ring
    exact_mod_cast this
  omega

/-- `x ^ (2 (p + 1)) = (x²) ^ p x |x|`, if `2 (p + 1)` is an integer and `p` is not. -/
theorem rpow_two_mul_succ_eq_sq_rpow_mul_abs {x p : ℝ} (hx : x ≠ 0) (h : ∃ k : ℤ, 2 * (p + 1) = k) (hp : ¬ ∃ k : ℤ, p = k) :
    x ^ (2 * (p + 1)) = (x ^ 2) ^ p * (x * |x|) := by
  obtain ⟨k, h⟩ := h
  have hk : Odd k := by
    by_contra hk
    obtain ⟨j, rfl⟩ := Int.not_odd_iff_even.1 hk
    exact hp ⟨j - 1, by push_cast at h ⊢; linarith⟩
  have hx' := abs_pos.2 hx
  have e : |x| ^ (2 * (p + 1)) = (x ^ 2) ^ p * |x| ^ 2 := by
    rw [mul_add, Real.rpow_add hx', Real.rpow_mul hx'.le, Real.rpow_two, sq_abs, mul_one,
      Real.rpow_two, sq_abs]
  rcases lt_or_gt_of_ne hx with h₀ | h₀
  · have : x ^ (2 * (p + 1)) = -|x| ^ (2 * (p + 1)) := by
      rw [h, Real.rpow_intCast, Real.rpow_intCast, abs_of_neg h₀, hk.neg_zpow, neg_neg]
    rw [this, e, abs_of_neg h₀]
    ring
  · rw [abs_of_pos h₀] at e ⊢
    rw [e]
    ring

theorem rpow_quarter {u : ℝ} (hu : 0 < u) : (u ^ (4⁻¹ : ℝ)) ^ (4 : ℝ) = u := by
  rw [← Real.rpow_mul hu.le]; norm_num

theorem hasStrictDerivAt_rpow_quarter {f : ℝ → ℝ} {f' v : ℝ} (hf : HasStrictDerivAt f f' v)
    (hv : 0 < f v) :
    HasStrictDerivAt (fun w => f w ^ (4⁻¹ : ℝ)) (f' * (f v ^ (4⁻¹ : ℝ) * (4 * f v)⁻¹)) v := by
  refine ((Real.hasStrictDerivAt_rpow_const_of_ne hv.ne' _).comp v hf).congr_deriv ?_
  rw [Real.rpow_sub_one hv.ne', mul_inv]
  ring

theorem hasStrictDerivAt_inv {v : ℝ} (hv : v ≠ 0) :
    HasStrictDerivAt (fun w : ℝ => w⁻¹) (-(v ^ 2)⁻¹) v :=
  _root_.hasStrictDerivAt_inv hv

end RealRule

end OSR.FractionalPower
