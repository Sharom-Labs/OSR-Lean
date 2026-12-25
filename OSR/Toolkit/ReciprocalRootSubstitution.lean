module

public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.PowerIdentities
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Substitution of `1/(b x)^(1/k)`

`substitutionHoldsForAllExponents_reciprocal_root` proves a rule with `y = 1/(b x)^(1/k)`, for the denominator `k` of the exponent `m`
of `(b x)^m`, from the two integrands at one point.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `Denominator[m]`. -/
local notation "den[" m "]" => Expr.head ⟨"rubi1", "Denominator"⟩ (Expr.args [Expr.var m])

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {env : String → 𝕜} {v w y : 𝕜} {x n m b d : String} {q : ℚ} {A B : String → 𝕜} {e e' s a a' : Expr}

/-- `(b x)^m = (y^(k (m + 1) + 1))⁻¹ (b x)^(1/k - 1) / (b x)^(2/k)` with `y = 1/(b x)^(1/k)`. -/
theorem EqualValuesUpToFactor.reciprocal_root (K : PowerDerivativeLaws I P)
    (r : IsRootSubstitutionAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w) (hmx : m ≠ x := by decide) :
    EqualValuesUpToFactor I P (w * (y ^ 2)⁻¹) (Function.update env x v) (Function.update env x y⁻¹)
      (.pow (.app2 .mul (.var b) (.var x)) (.var m))
      (.pow (.pow (.var x) (.app2 .add (.app2 .mul den[m] (.app2 .add (.var m) (.int 1))) (.int 1)))
        (.int (-1))) := by
  intro _
  obtain ⟨hd, he⟩ := r.den y⁻¹
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have h0 := r.ne
  have hi : y⁻¹ ≠ 0 := inv_ne_zero h0
  have h1 : evalWithPowers I P (Function.update env x y⁻¹)
      (.app2 .add (.app2 .mul den[m] (.app2 .add (.var m) (.int 1))) (.int 1)) =
      ((q.num + q.den + 1 : ℤ) : 𝕜) := by
    simp only [evalWithPowers] at he ⊢
    rw [he, Function.update_of_ne hmx, r.exp, Rat.cast_def]
    push_cast
    field_simp
  have h2 : evalWithPowers I P (Function.update env x y⁻¹) (.pow (.var x)
      (.app2 .add (.app2 .mul den[m] (.app2 .add (.var m) (.int 1))) (.int 1))) =
      y⁻¹ ^ (q.num + q.den + 1 : ℤ) := by
    rw [show evalWithPowers I P _ (.pow (.var x) _) = P.pow _ _ from rfl, h1, K.pow_int]
    simp [evalWithPowers]
  refine ⟨⟨⟨trivial, ⟨⟨hd, trivial, trivial⟩, trivial⟩, .inr ?_⟩, trivial,
    .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => ?_⟩⟩, ?_⟩
  · rw [h1]
    simpa [evalWithPowers] using K.int_defined _ (q.num + q.den + 1) hi
  · rw [h2]
    exact zpow_ne_zero _ hi
  · rw [show evalWithPowers I P _ (.pow (.pow (.var x) _) (.int (-1))) = P.pow _ _ from rfl, h2,
      r.weight]
    simp only [evalWithPowers, Function.update_of_ne hmx, Int.cast_neg, Int.cast_one, K.pow_neg_one]
    have := r.pow
    simp only [evalWithPowers] at this
    rw [this, inv_zpow, inv_inv, zpow_add₀ h0, zpow_add₀ h0, zpow_natCast, zpow_one]
    field_simp

omit [CharZero 𝕜] in
/-- The factor that carries the weight stays the last one. -/
theorem EqualValuesUpToFactor.insert_factor_before_weight (h : EqualValuesUpToFactor I P w A B e (.app2 .mul a s)) (ha : EqualValues I P A B e' a') :
    EqualValuesUpToFactor I P w A B (.app2 .mul e e') (.app2 .mul (.app2 .mul a a') s) := by
  intro hd
  obtain ⟨d, h1⟩ := h hd.1
  obtain ⟨d', h2⟩ := ha hd.2
  exact ⟨⟨⟨d.1, d'⟩, d.2⟩, by simp only [evalWithPowers] at h1 ⊢; rw [h1, h2]; ring⟩

end

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {env : String → 𝕜} {v w y : 𝕜} {x n m b d N : String} {q : ℚ} {cs : List Condition} {F H : Expr}

/-- `d x^n = d b^(-n) y^(-k n)` with `y = 1/(b x)^(1/k)`; `n` is an integer or `b` is positive. -/
theorem EqualValues.reciprocal_root (O : InterpretationLawsNearPoint I P) (J : PowerIdentities I P) (L : PowersOfNaturalRootsLaw P)
    (r : IsRootSubstitutionAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w)
    (hb : env b ≠ 0) (hn : (∃ z : ℤ, env n = z) ∨ I.lt 0 (env b)) {f g : Expr}
    (hf : DefinedWithPowers I P (Function.update env x y⁻¹) f ∧
      evalWithPowers I P (Function.update env x y⁻¹) f = -env n)
    (hg : DefinedWithPowers I P (Function.update env x y⁻¹) g ∧
      evalWithPowers I P (Function.update env x y⁻¹) g = -((q.den : 𝕜) * env n))
    (hnx : n ≠ x := by decide) (hbx : b ≠ x := by decide) (hdx : d ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y⁻¹)
      (.app2 .mul (.var d) (.pow (.var x) (.var n)))
      (.app2 .mul (.app2 .mul (.var d) (.pow (.var b) f)) (.pow (.var x) g)) := by
  intro h
  have hx := h.2.2.2.resolve_left (by simp [Expr.closed])
  have hr := r.root_defined
  have hy := r.root
  simp only [evalWithPowers, Function.update_self, Function.update_of_ne hnx, Function.update_of_ne hbx]
    at hx hr hy
  obtain ⟨b1, -, b3⟩ := O.scale (env b) v (env n) hn (O.scale_mul _ _ _ hn hb hx)
  obtain ⟨y1, y2⟩ := L _ (env n) q.den q.den_ne_zero hr (O.scale_mul _ _ _ hn hb hx)
  rw [← hy] at y1 y2
  obtain ⟨z1, z2⟩ := J.inv _ _ y1
  have b4 := O.alg.mul_int _ _ (-1) b1
  have b5 := O.alg.ne_zero _ _ b1
  rw [Int.cast_neg, Int.cast_one, mul_neg_one, zpow_neg_one] at b4
  refine ⟨⟨⟨trivial, trivial, hf.1, .inr ?_⟩, trivial, hg.1, .inr ?_⟩, ?_⟩
  · rw [hf.2]; simpa [evalWithPowers, hbx] using b4.1
  · rw [hg.2]; simpa [evalWithPowers] using z1
  · simp only [evalWithPowers] at hf hg ⊢
    rw [hf.2, hg.2, Function.update_self, Function.update_self, Function.update_of_ne hnx,
      Function.update_of_ne hbx, Function.update_of_ne hdx, Function.update_of_ne hdx, z2, y2, b3, b4.2]
    field_simp

/-- `d x^n = d y^(k n) / b^n` with `y = (b x)^(1/k)`; `n` is an integer or `b` is positive. -/
theorem EqualValues.mul_pow_of_scaled_root_substitution_of_int_or_pos (O : InterpretationLawsNearPoint I P) (L : PowersOfNaturalRootsLaw P)
    (r : IsRootSubstitutionAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w)
    (hb : env b ≠ 0) (hn : (∃ z : ℤ, env n = z) ∨ I.lt 0 (env b)) {f g : Expr}
    (hf : DefinedWithPowers I P (Function.update env x y) f ∧
      evalWithPowers I P (Function.update env x y) f = env n)
    (hg : DefinedWithPowers I P (Function.update env x y) g ∧
      evalWithPowers I P (Function.update env x y) g = (q.den : 𝕜) * env n)
    (hnx : n ≠ x := by decide) (hbx : b ≠ x := by decide) (hdx : d ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x y)
      (.app2 .mul (.var d) (.pow (.var x) (.var n)))
      (.app2 .mul (.app2 .mul (.var d) (.pow (.var x) g)) (.pow (.pow (.var b) f) (.int (-1)))) := by
  intro h
  have hx := h.2.2.2.resolve_left (by simp [Expr.closed])
  have hr := r.root_defined
  have hy := r.root
  simp only [evalWithPowers, Function.update_self, Function.update_of_ne hnx, Function.update_of_ne hbx]
    at hx hr hy
  obtain ⟨b1, -, b3⟩ := O.scale (env b) v (env n) hn (O.scale_mul _ _ _ hn hb hx)
  obtain ⟨y1, y2⟩ := L _ (env n) q.den q.den_ne_zero hr (O.scale_mul _ _ _ hn hb hx)
  rw [← hy] at y1 y2
  have b5 := O.alg.ne_zero _ _ b1
  refine ⟨⟨⟨trivial, trivial, hg.1, .inr ?_⟩, ⟨trivial, hf.1, .inr ?_⟩, trivial,
    .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => ?_⟩⟩, ?_⟩
  · rw [hg.2]; simpa [evalWithPowers] using y1
  · rw [hf.2]; simpa [evalWithPowers, hbx] using b1
  · simp only [evalWithPowers] at hf ⊢
    rw [hf.2, Function.update_of_ne hbx]
    exact b5
  · simp only [evalWithPowers] at hf hg ⊢
    rw [hf.2, hg.2, Function.update_self, Function.update_self, Function.update_of_ne hnx,
      Function.update_of_ne hbx, Function.update_of_ne hdx, Function.update_of_ne hdx, y2, b3,
      Int.cast_neg, Int.cast_one, O.pow.pow_neg_one]
    field_simp

/-- `n` is an integer or `b` is positive. -/
theorem exists_int_eq_or_pos_of_condition (h : ConditionHoldsWithPowers I P env (.or (.int (.var n)) (.gt (.var b) (.int 0)))) :
    (∃ z : ℤ, env n = z) ∨ I.lt 0 (env b) := by
  simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.toInt?_eq] using h

/-- As `exists_int_eq_or_pos_of_condition`, for `j = 2 n`. -/
theorem exists_int_eq_or_pos_of_eq_two_mul {j : String} (hj : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n))))
    (h : (∃ z : ℤ, env n = z) ∨ I.lt 0 (env b)) : (∃ z : ℤ, env j = z) ∨ I.lt 0 (env b) :=
  h.imp_left fun ⟨z, hz⟩ => ⟨2 * z, by have := hj.2.2; simp [evalWithPowers] at this; simp [this, hz]⟩

section
variable {B : String → 𝕜} {j : String}

/-- The exponent `-n`. -/
theorem evalWithPowers_neg_one_mul_variable (h : B n = env n) : DefinedWithPowers I P B (.app2 .mul (.int (-1)) (.var n)) ∧
    evalWithPowers I P B (.app2 .mul (.int (-1)) (.var n)) = -env n :=
  ⟨⟨trivial, trivial⟩, by simp [evalWithPowers, h]⟩

/-- The exponent `-2 n = -j`. -/
theorem evalWithPowers_neg_two_mul_variable (hj : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n))))
    (h : B n = env n) : DefinedWithPowers I P B (.app2 .mul (.int (-2)) (.var n)) ∧
    evalWithPowers I P B (.app2 .mul (.int (-2)) (.var n)) = -env j :=
  ⟨⟨trivial, trivial⟩, by have := hj.2.2; simp [evalWithPowers] at this; simp [evalWithPowers, h, this]⟩

/-- The exponent `2 n = j`. -/
theorem evalWithPowers_two_mul_variable (hj : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n))))
    (h : B n = env n) : DefinedWithPowers I P B (.app2 .mul (.int 2) (.var n)) ∧
    evalWithPowers I P B (.app2 .mul (.int 2) (.var n)) = env j :=
  ⟨⟨trivial, trivial⟩, by have := hj.2.2; simp [evalWithPowers] at this; simp [evalWithPowers, h, this]⟩

/-- The exponent `-k n`. -/
theorem evalWithPowers_neg_denominator_mul_variable {g : Expr} (r : IsRootSubstitutionAt I P env x g m q v y w) (t : 𝕜)
    (hnx : n ≠ x := by decide) :
    DefinedWithPowers I P (Function.update env x t) (.app2 .mul (.app2 .mul (.int (-1)) den[m]) (.var n)) ∧
      evalWithPowers I P (Function.update env x t) (.app2 .mul (.app2 .mul (.int (-1)) den[m]) (.var n)) =
        -((q.den : 𝕜) * env n) :=
  ⟨⟨⟨trivial, (r.den t).1⟩, trivial⟩, by
    have h := (r.den t).2
    simp only [evalWithPowers] at h ⊢
    rw [h, Function.update_of_ne hnx]; push_cast; ring⟩

/-- The exponent `-2 k n = -k j`. -/
theorem evalWithPowers_neg_two_mul_denominator_mul_variable {g : Expr} (r : IsRootSubstitutionAt I P env x g m q v y w) (t : 𝕜)
    (hj : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n)))) (hnx : n ≠ x := by decide) :
    DefinedWithPowers I P (Function.update env x t) (.app2 .mul (.app2 .mul (.int (-2)) den[m]) (.var n)) ∧
      evalWithPowers I P (Function.update env x t) (.app2 .mul (.app2 .mul (.int (-2)) den[m]) (.var n)) =
        -((q.den : 𝕜) * env j) :=
  ⟨⟨⟨trivial, (r.den t).1⟩, trivial⟩, by
    have h := (r.den t).2
    have hj := hj.2.2
    simp only [evalWithPowers] at h hj ⊢
    rw [h, Function.update_of_ne hnx, hj]; push_cast; ring⟩
end

/-- `∫ F dx = -(k/b) (∫ H dy)[y = 1/(b x)^(1/k)]`, where `(b x)^m` occurs in `F` and `k` is the
denominator of the rational number `m`. -/
theorem substitutionHoldsForAllExponents_reciprocal_root (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (D : DenominatorHeadHasItsMeaning I)
    (hb : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0)
    (ho : (Expr.pow (.app2 .mul (.var b) (.var x)) (.var m)).occurs F = true)
    (hm : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ q : ℚ, env m = q)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ (q : ℚ) (v y w : 𝕜),
      IsRootSubstitutionAt I P env x (.app2 .mul (.var b) (.var x)) m q v y w →
        EqualValuesUpToFactor I P (w * (y ^ 2)⁻¹) (Function.update env x v) (Function.update env x y⁻¹) F H)
    (hmx : m ≠ x := by decide) (hNx : N ≠ x := by decide) (hmN : m ≠ N := by decide)
    (hbx : b ≠ x := by decide) (hbN : b ≠ N := by decide) :
    SubstitutionHoldsForAllExponents I P x cs F
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) den[m]) (.pow (.var b) (.int (-1)))) (.var N))
      [(N, H)]
      [(N, .app2 .mul (.int 1) (.pow (.pow (.app2 .mul (.var b) (.var x))
        (.app2 .mul (.int 1) (.pow den[m] (.int (-1))))) (.int (-1))))] := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hd => ?_
  obtain ⟨q, hq⟩ := hm env hcs
  have hβ := hb env hcs
  have hk : (q.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hD : ∀ E : String → 𝕜, E m = env m → DefinedWithPowers I P E den[m] ∧ evalWithPowers I P E den[m] = q.den :=
    fun E hE => D.evalWithPowers_denominator_eq_den (hE.trans hq)
  have hg : ∀ v, evalWithPowers I P (Function.update env x v) (.app2 .mul (.var b) (.var x)) = env b * v :=
    fun v => by simp [evalWithPowers, hbx]
  have hp : ∀ v, DefinedWithPowers I P (Function.update env x v) F → P.powDefined (env b * v) (env m) :=
    fun v hv => by
      have := ((definedWithPowers_of_occurs rfl F ho).1 hv).2.2
      simpa [Expr.closed, evalWithPowers, hmx, hbx] using this
  have hr : ∀ v, DefinedWithPowers I P (Function.update env x v) F →
      P.powDefined (env b * v) (q.den : 𝕜)⁻¹ := fun v hv => A.root_defined K (hq ▸ hp v hv)
  have hv : ∀ v, evalWithPowers I P (Function.update env x v) (.app2 .mul (.int 1)
      (.pow (.pow (.app2 .mul (.var b) (.var x))
        (.app2 .mul (.int 1) (.pow den[m] (.int (-1))))) (.int (-1)))) =
        (P.pow (env b * v) (q.den : 𝕜)⁻¹)⁻¹ ∧ (P.powDefined (env b * v) (q.den : 𝕜)⁻¹ →
      DefinedWithPowers I P (Function.update env x v) (.app2 .mul (.int 1)
        (.pow (.pow (.app2 .mul (.var b) (.var x))
          (.app2 .mul (.int 1) (.pow den[m] (.int (-1))))) (.int (-1))))) := fun v => by
    obtain ⟨d, e⟩ := hD (Function.update env x v) (Function.update_of_ne hmx _ _)
    have e2 : evalWithPowers I P (Function.update env x v) (.app2 .mul (.int 1) (.pow den[m] (.int (-1)))) =
        (q.den : 𝕜)⁻¹ := by
      simp only [evalWithPowers] at e ⊢
      rw [e, Int.cast_neg, Int.cast_one, K.pow_neg_one, one_mul]
    have e3 : evalWithPowers I P (Function.update env x v) (.pow (.app2 .mul (.var b) (.var x))
        (.app2 .mul (.int 1) (.pow den[m] (.int (-1))))) = P.pow (env b * v) (q.den : 𝕜)⁻¹ := by
      rw [show evalWithPowers I P _ (.pow (.app2 .mul (.var b) (.var x)) _) = P.pow _ _ from rfl, e2, hg]
    refine ⟨?_, fun h => ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, d, trivial, .inl ⟨rfl, -1,
      by simp [evalWithPowers], fun _ => by rw [e]; exact hk⟩⟩, .inr (by rw [e2, hg]; exact h)⟩, trivial,
      .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => by rw [e3]; exact A.ne_zero _ _ h⟩⟩⟩
    rw [show evalWithPowers I P _ (.app2 .mul (.int 1) (.pow _ (.int (-1)))) =
      ((1 : ℤ) : 𝕜) * P.pow (evalWithPowers I P _ _) ((-1 : ℤ) : 𝕜) from rfl, e3, Int.cast_neg, Int.cast_one,
      K.pow_neg_one, one_mul]
  have r := fun v hv' => IsRootSubstitutionAt.of_powDefined (g := .app2 .mul (.var b) (.var x)) (v := v) K A D hq hmx
    (by rw [hg]; exact hp v hv')
  simp only [hg] at r
  have ht := hd.self_of_nhds
  have h1 : P.powDefined (env b * t) ((q.den : 𝕜)⁻¹ - 1) :=
    K.defined_of_eq_add_int (-1) (hr t ht) (by push_cast; ring)
  have h2 := A.ne_zero _ _ h1
  have h3 := A.ne_zero _ _ (hr t ht)
  refine ⟨-(q.den * (env b)⁻¹), -((q.den : 𝕜)⁻¹ * P.pow (env b * t) ((q.den : 𝕜)⁻¹ - 1) * env b) /
    (P.pow (env b * t) (q.den : 𝕜)⁻¹) ^ 2, ?_⟩
  simp only [(hv _).1]
  refine ⟨hd.mono fun v hv' => (hv v).2 (hr v hv'), ?_, ?_,
    hd.mono fun v hv' => (h env hcs q v _ _ (r v hv') hv').1, ?_, fun Φ v => ?_⟩
  · have hl : HasStrictDerivAt (fun v => env b * v) (env b) t := by
      simpa using (hasStrictDerivAt_id t).const_mul (env b)
    have := (hasStrictDerivAt_inv h3).comp t ((K.hasStrictDerivAt (hr t ht)).comp t hl)
    exact this.congr_deriv (by rw [neg_div, div_eq_mul_inv]; ring)
  · exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero (inv_ne_zero hk) h2) hβ))
      (pow_ne_zero 2 h3)
  · rw [(h env hcs q t _ _ (r t ht) ht).2]
    field_simp
  · obtain ⟨d, e⟩ := hD (assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] [(N, .app2 .mul (.int 1)
      (.pow (.pow (.app2 .mul (.var b) (.var x))
        (.app2 .mul (.int 1) (.pow den[m] (.int (-1))))) (.int (-1))))] Φ x v)
        (by simp [assignmentWithSubstitutedIntegralValuesWithPowers, hmx, hmN])
    have hb' : ∀ T, assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] T Φ x v b = env b := fun T => by
      simp [assignmentWithSubstitutedIntegralValuesWithPowers, hbx, hbN]
    have hN : ∀ S, assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] [(N, S)] Φ x v N =
        Φ N (evalWithPowers I P (Function.update env x v) S) := fun S => by simp [assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hNx]
    refine ⟨⟨⟨⟨trivial, d⟩, trivial, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => ?_⟩⟩,
      trivial⟩, ?_⟩
    · simpa only [evalWithPowers, hb'] using hβ
    · simp only [evalWithPowers] at e ⊢
      rw [e, hb', Int.cast_neg, Int.cast_one, K.pow_neg_one]
      rw [hN, (hv v).1]
      ring
end

end OSR.Toolkit
