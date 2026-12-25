module

public import OSR.HeadSemantics
public import OSR.Toolkit.CarriedIntegrand
import Mathlib.Data.String.Basic
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# The substitution `y = 1/x`

`substitutionHoldsForAllExponents_reciprocal` proves `∫ F dx = -(∫ H dy)[y = 1/x]` from `F = H(1/x) · x⁻²`,
which the lemmas of `OSR.Toolkit.CarriedIntegrand` and the ones here build up along the integrand.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

section

variable {𝕜 : Type} [Field 𝕜] {I : FieldInterpretation 𝕜}

/-- `(1/u) ^ (-p) = u ^ p`. -/
def PowersOfReciprocalsLaw (P : PowerExtension I) : Prop :=
  ∀ u p, P.powDefined u p → P.powDefined u⁻¹ (-p) ∧ P.pow u⁻¹ (-p) = P.pow u p

end

theorem PowersOfReciprocalsLaw.real : PowersOfReciprocalsLaw PowerExtension.real := by
  rintro u p (hu | ⟨hu, k, rfl⟩)
  · refine ⟨.inl (inv_pos.2 hu), ?_⟩
    change u⁻¹ ^ (-p) = u ^ p
    rw [Real.rpow_neg (inv_pos.2 hu).le, Real.inv_rpow hu.le, inv_inv]
  · refine ⟨.inr ⟨inv_ne_zero hu, -k, by push_cast; ring⟩, ?_⟩
    change u⁻¹ ^ (-(k : ℝ)) = u ^ (k : ℝ)
    rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg, inv_zpow, inv_inv]

theorem reciprocal_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) : z⁻¹ ∈ Complex.slitPlane := by
  have h0 := Complex.normSq_pos.2 (Complex.slitPlane_ne_zero hz)
  rw [Complex.mem_slitPlane_iff] at hz ⊢
  rw [Complex.inv_re, Complex.inv_im]
  exact hz.imp (fun h => div_pos h h0) fun h => div_ne_zero (neg_ne_zero.2 h) h0.ne'

theorem PowersOfReciprocalsLaw.complex : PowersOfReciprocalsLaw PowerExtension.complex := by
  rintro u p (hu | ⟨hu, k, rfl⟩)
  · refine ⟨.inl (reciprocal_mem_slitPlane hu), ?_⟩
    change u⁻¹ ^ (-p) = u ^ p
    rw [Complex.cpow_neg, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi hu), inv_inv]
  · refine ⟨.inr ⟨inv_ne_zero hu, -k, by push_cast; ring⟩, ?_⟩
    change u⁻¹ ^ (-(k : ℂ)) = u ^ (k : ℂ)
    rw [← Int.cast_neg, Complex.cpow_intCast, Complex.cpow_intCast, zpow_neg, inv_zpow, inv_inv]

theorem PowersOfReciprocalsLaw.realWithHeads (E : HeadInterpretation ℝ) : PowersOfReciprocalsLaw (PowerExtension.realWithHeads E) := real

theorem PowersOfReciprocalsLaw.complexWithHeads (E : HeadInterpretation ℂ) : PowersOfReciprocalsLaw (PowerExtension.complexWithHeads E) := complex

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {A B env : String → 𝕜} {v w : 𝕜} {x n m j : String} {a b c d a' b' h e f : Expr}

theorem EqualValuesUpToFactor.assoc (h₁ : EqualValuesUpToFactor I P w A B (.app2 .mul a (.app2 .mul b c)) h) :
    EqualValuesUpToFactor I P w A B (.app2 .mul (.app2 .mul a b) c) h := fun hd => by
  obtain ⟨d, e⟩ := h₁ ⟨hd.1.1, hd.1.2, hd.2⟩
  exact ⟨d, by simp only [evalWithPowers] at e ⊢; rw [← e]; ring⟩

theorem EqualValuesUpToFactor.assoc_of_four_factors (h₁ : EqualValuesUpToFactor I P w A B (.app2 .mul a (.app2 .mul (.app2 .mul b c) d)) h) :
    EqualValuesUpToFactor I P w A B (.app2 .mul (.app2 .mul (.app2 .mul a b) c) d) h := fun hd => by
  obtain ⟨d, e⟩ := h₁ ⟨hd.1.1.1, ⟨hd.1.1.2, hd.1.2⟩, hd.2⟩
  exact ⟨d, by simp only [evalWithPowers] at e ⊢; rw [← e]; ring⟩

/-- `x ^ n = y ^ (-n)`. -/
theorem EqualValues.variable_pow_of_reciprocal_substitution (R : PowersOfReciprocalsLaw P) (hnx : n ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.var x) (.var n)) (.pow (.var x) (.app2 .mul (.int (-1)) (.var n))) := by
  intro h
  have h : P.powDefined v (env n) := by simpa [DefinedWithPowers, evalWithPowers, hnx] using h
  simpa [DefinedWithPowers, evalWithPowers, hnx] using R _ _ h

/-- `x ^ n2 = y ^ (-2 n)` where `n2 = 2 n`. -/
theorem EqualValues.variable_pow_two_mul_of_reciprocal_substitution (R : PowersOfReciprocalsLaw P)
    (hk : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n))))
    (hnx : n ≠ x := by decide) (hjx : j ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.var x) (.var j)) (.pow (.var x) (.app2 .mul (.int (-2)) (.var n))) := by
  intro h
  have hj : env j = 2 * env n := by simpa [evalWithPowers] using hk.2.2
  have h : P.powDefined v (env j) := by simpa [DefinedWithPowers, evalWithPowers, hjx] using h
  simpa [DefinedWithPowers, evalWithPowers, hnx, hjx, hj] using R _ _ h

theorem PowerDerivativeLaws.ne_zero_of_pow_neg_one (K : PowerDerivativeLaws I P)
    (h : DefinedWithPowers I P A (.pow a (.int (-1)))) : evalWithPowers I P A a ≠ 0 := by
  obtain ⟨-, -, ⟨-, k, hk, h⟩ | h⟩ := h
  · simp [evalWithPowers] at hk
    subst hk
    exact h (by norm_num)
  · exact K.ne_zero _ _ h

/-- `1 / (c x) = y / c`. -/
theorem EqualValues.inv_mul_variable_of_reciprocal_substitution (K : PowerDerivativeLaws I P) (hnx : n ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.app2 .mul (.var n) (.var x)) (.int (-1)))
      (.app2 .mul (.var x) (.pow (.var n) (.int (-1)))) := by
  intro h
  have h : (env n ≠ 0 ∧ v ≠ 0) := by
    obtain ⟨-, -, ⟨-, k, hk, h⟩ | h⟩ := h
    · simp [evalWithPowers] at hk
      subst hk
      simpa [evalWithPowers, hnx] using h (by norm_num)
    · simpa [evalWithPowers, hnx] using K.ne_zero _ _ h
  simp [DefinedWithPowers, evalWithPowers, hnx, h.1, K.pow_neg_one, mul_comm]

/-- `x ^ m = y ^ (-(m + 2)) · x⁻²`. -/
theorem EqualValuesUpToFactor.variable_pow_of_reciprocal_substitution (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) (hv : v ≠ 0)
    (hmx : m ≠ x := by decide) :
    EqualValuesUpToFactor I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.var x) (.var m))
      (.pow (.pow (.var x) (.app2 .add (.var m) (.int 2))) (.int (-1))) := by
  intro h
  have h : P.powDefined v (env m) := by simpa [DefinedWithPowers, evalWithPowers, hmx] using h
  have h0 := A.ne_zero _ _ h
  obtain ⟨d₁, e₁⟩ := A.mul_int _ _ (-1) h
  obtain ⟨d₂, e₂⟩ := R _ _ (K.shift_defined _ _ (-2) d₁)
  have he : -(env m * ((-1 : ℤ) : 𝕜) + ((-2 : ℤ) : 𝕜)) = env m + 2 := by push_cast; ring
  rw [K.pow_add_int _ _ _ hv, e₁, he] at e₂
  rw [he] at d₂
  simp only [DefinedWithPowers, evalWithPowers, Expr.closed, Function.update_self, Function.update_of_ne hmx,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, K.pow_neg_one, e₂]
  refine ⟨⟨⟨trivial, ⟨trivial, trivial⟩, .inr d₂⟩, trivial,
    .inl ⟨trivial, -1, by simp, fun _ => ?_⟩⟩, ?_⟩
  · simp [h0, hv]
  · simp only [zpow_neg, zpow_one, mul_inv, inv_inv]
    rw [mul_assoc, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 hv), mul_one]

/-- `1/x = (1/y) · x⁻²`. -/
theorem EqualValuesUpToFactor.inv_variable_of_reciprocal_substitution (K : PowerDerivativeLaws I P) (hv : v ≠ 0) :
    EqualValuesUpToFactor I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.pow (.var x) (.int (-1))) (.pow (.var x) (.int (-1))) := by
  intro _
  refine ⟨by simp [DefinedWithPowers, evalWithPowers, hv], ?_⟩
  simp [evalWithPowers, K.pow_neg_one]
  field_simp

/-- `1/D = 1/(y² D) · x⁻²`. -/
theorem EqualValuesUpToFactor.inv_of_reciprocal_substitution (K : PowerDerivativeLaws I P) (hv : v ≠ 0)
    (ha : EqualValues I P (Function.update env x v) (Function.update env x v⁻¹) a a') :
    EqualValuesUpToFactor I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.pow a (.int (-1))) (.pow (.app2 .mul (.pow (.var x) (.int 2)) a') (.int (-1))) := by
  intro h
  have h0 := K.ne_zero_of_pow_neg_one h
  obtain ⟨d, e⟩ := ha h.1
  refine ⟨⟨⟨⟨trivial, trivial, .inl ⟨rfl, 2, by simp [evalWithPowers], by simp⟩⟩, d⟩, trivial,
    .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => ?_⟩⟩, ?_⟩
  · simpa [evalWithPowers, K.pow_ofNat, hv, e] using h0
  · simp only [evalWithPowers, e]
    simp [K.pow_ofNat, K.pow_neg_one, hv]

/-- `x ^ m / D = 1/(y ^ (m + 2) D) · x⁻²`. -/
theorem EqualValuesUpToFactor.variable_pow_mul_inv_of_reciprocal_substitution (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) (hv : v ≠ 0)
    (ha : EqualValues I P (Function.update env x v) (Function.update env x v⁻¹) a a')
    (hmx : m ≠ x := by decide) :
    EqualValuesUpToFactor I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹)
      (.app2 .mul (.pow (.var x) (.var m)) (.pow a (.int (-1))))
      (.pow (.app2 .mul (.pow (.var x) (.app2 .add (.var m) (.int 2))) a') (.int (-1))) := by
  intro h
  have h0 := K.ne_zero_of_pow_neg_one h.2
  obtain ⟨d, e⟩ := ha h.2.1
  obtain ⟨d', e'⟩ := variable_pow_of_reciprocal_substitution K A R hv hmx h.1
  have h1 := K.ne_zero_of_pow_neg_one d'
  refine ⟨⟨⟨d'.1, d⟩, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => ?_⟩⟩, ?_⟩
  · simp only [evalWithPowers, e] at h1 ⊢
    exact mul_ne_zero h1 h0
  · rw [show evalWithPowers I P _ (.app2 .mul (.pow (.var x) (.var m)) (.pow a (.int (-1)))) =
      _ * _ from rfl, e']
    simp only [evalWithPowers, e, Int.cast_neg, Int.cast_one, K.pow_neg_one, mul_inv]
    ring

theorem EqualValuesUpToFactor.one_mul (ha : EqualValuesUpToFactor I P w A B a a') :
    EqualValuesUpToFactor I P w A B a (.app2 .mul (.int 1) a') := fun h => by
  obtain ⟨d, e⟩ := ha h
  exact ⟨⟨trivial, d⟩, by simpa [evalWithPowers] using e⟩

theorem EqualValuesUpToFactor.right_comm (hb : EqualValues I P A B b b') (h₁ : EqualValuesUpToFactor I P w A B (.app2 .mul a c) d) :
    EqualValuesUpToFactor I P w A B (.app2 .mul (.app2 .mul a b) c) (.app2 .mul b' d) := fun h => by
  obtain ⟨d, e⟩ := hb h.1.2
  obtain ⟨d', e'⟩ := h₁ ⟨h.1.1, h.2⟩
  refine ⟨⟨d, d'⟩, ?_⟩
  simp only [evalWithPowers, e] at e' ⊢
  linear_combination evalWithPowers I P A b * e'

/-- `K = K · y⁻² · x⁻²`. -/
theorem EqualValuesUpToFactor.mul_inv_sq_of_reciprocal_substitution (K : PowerDerivativeLaws I P) (hv : v ≠ 0)
    (ha : EqualValues I P (Function.update env x v) (Function.update env x v⁻¹) a a') :
    EqualValuesUpToFactor I P (v ^ 2)⁻¹ (Function.update env x v) (Function.update env x v⁻¹) a
      (.app2 .mul a' (.pow (.pow (.var x) (.int 2)) (.int (-1)))) := by
  intro h
  obtain ⟨d, e⟩ := ha h
  refine ⟨⟨d, ⟨⟨trivial, trivial, .inl ⟨rfl, 2, by simp [evalWithPowers], by simp⟩⟩, trivial,
    .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => ?_⟩⟩⟩, ?_⟩
  · simpa [evalWithPowers, K.pow_ofNat] using hv
  · simp only [evalWithPowers, e]
    simp [K.pow_ofNat, K.pow_neg_one, hv]

/-- `∫ F dx = -(∫ H dy)[y = 1/x]`, where `F = H(1/x) · x⁻²`. -/
theorem substitutionHoldsForAllExponents_reciprocal [CompleteSpace 𝕜] (K : PowerDerivativeLaws I P) {x N : String}
    {cs : List Condition} {F H g : Expr}
    (hg : g = .pow (.var x) (.int (-1)) ∨ g = .app2 .mul (.int 1) (.pow (.var x) (.int (-1))))
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ v,
      DefinedWithPowers I P (Function.update env x v) F → v ≠ 0 ∧ EqualValuesUpToFactor I P (v ^ 2)⁻¹
        (Function.update env x v) (Function.update env x v⁻¹) F H)
    (hNx : N ≠ x := by decide) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul (.int (-1)) (.var N)) [(N, H)] [(N, g)] := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hd => ⟨-1, -(t ^ 2)⁻¹, ?_⟩
  have he : ∀ v, evalWithPowers I P (Function.update env x v) g = v⁻¹ := fun v => by
    obtain rfl | rfl := hg <;> simp [evalWithPowers, K.pow_neg_one]
  have h0 : ∀ v, v ≠ 0 → DefinedWithPowers I P (Function.update env x v) g := fun v hv => by
    obtain rfl | rfl := hg <;> simp [DefinedWithPowers, evalWithPowers, hv]
  have ht := (h env hcs t hd.self_of_nhds).1
  simp only [he]
  refine ⟨hd.mono fun v hv => h0 v (h env hcs v hv).1, hasStrictDerivAt_inv ht,
    neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ ht)),
    hd.mono fun v hv => ((h env hcs v hv).2 hv).1, ?_, fun Φ v => ?_⟩
  · rw [((h env hcs t hd.self_of_nhds).2 hd.self_of_nhds).2]
    ring
  · simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hNx, he]

/-- A power with a variable exponent is defined only at a nonzero base. -/
theorem PowerDerivativeLaws.ne_zero_of_variable_pow_occurs (K : PowerDerivativeLaws I P) (n : String)
    (ho : (Expr.pow (.var x) (.var n)).occurs f = true)
    (h : DefinedWithPowers I P (Function.update env x v) f) : v ≠ 0 := by
  have h := (definedWithPowers_of_occurs rfl f ho).1 h
  simp only [DefinedWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or] at h
  simpa [evalWithPowers] using K.ne_zero _ _ h.2.2

theorem PowerDerivativeLaws.ne_zero_of_inv_variable_occurs (K : PowerDerivativeLaws I P)
    (ho : (Expr.pow (.var x) (.int (-1))).occurs f = true)
    (h : DefinedWithPowers I P (Function.update env x v) f) : v ≠ 0 := by
  obtain ⟨-, -, ⟨-, k, hk, h⟩ | h⟩ := (definedWithPowers_of_occurs rfl f ho).1 h
  · simp [evalWithPowers] at hk
    subst hk
    simpa [evalWithPowers] using h (by norm_num)
  · simpa [evalWithPowers] using K.ne_zero _ _ h

end OSR.FractionalPower
