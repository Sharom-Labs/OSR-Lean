module

public import OSR.Toolkit.CarriedIntegrand
import Mathlib.Data.String.Basic
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# The substitution `y = x ^ (m + 1)`

`substitutionHoldsForAllExponents_power_succ` proves `∫ F dx = (1/(m + 1)) · (∫ H dy)[y = x ^ (m + 1)]` where
`F = H(x ^ (m + 1)) · x ^ m`.  The other powers `x ^ j` of `F` have `j / (m + 1)` an integer.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {A B env : String → 𝕜} {v : 𝕜}
  {x n m j : String} {F H p : Expr}

/-- The factor `x ^ m` that the substitution takes out. -/
theorem eval_power_self (hmx : m ≠ x := by decide) :
    evalWithPowers I P (Function.update env x v) (.pow (.var x) (.var m)) = P.pow v (env m) := by
  simp [evalWithPowers, hmx]

/-- The value of a condition `e / (m + 1) ∈ ℤ`. -/
theorem PowerDerivativeLaws.int_over_succ (K : PowerDerivativeLaws I P) {e : Expr}
    (h : ConditionHoldsWithPowers I P env (.int (.app2 .mul e (.pow (.app2 .add (.var m) (.int 1)) (.int
      (-1)))))) :
    env m + 1 ≠ 0 ∧ ∃ k : ℤ, evalWithPowers I P env e = (env m + 1) * k := by
  obtain ⟨⟨-, d⟩, k, hk⟩ := h
  have h0 : env m + 1 ≠ 0 := by
    obtain ⟨-, -, ⟨-, i, hi, h⟩ | h⟩ := d
    · simp [evalWithPowers] at hi
      subst hi
      simpa [evalWithPowers] using h (by norm_num)
    · simpa [evalWithPowers] using K.ne_zero _ _ h
  have hk := (I.toInt?_eq _ _).1 hk
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, K.pow_neg_one] at hk
  exact ⟨h0, k, by rw [← hk]; field_simp⟩

theorem add_one_ne_zero_of_ne_neg_one_condition (h : ConditionHoldsWithPowers I P env (.ne (.var m) (.int (-1)))) : env m + 1 ≠ 0 := by
  have : env m ≠ -1 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h
  exact fun h => this (eq_neg_of_add_eq_zero_left h)

/-- `j = 2 n` is a multiple of `m + 1` if `n` is. -/
theorem PowerDerivativeLaws.int_multiple_of_succ_of_eq_two_mul (_ : PowerDerivativeLaws I P)
    (h : env m + 1 ≠ 0 ∧ ∃ k : ℤ, evalWithPowers I P env (.var n) = (env m + 1) * k)
    (hj : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n)))) :
    env m + 1 ≠ 0 ∧ ∃ k : ℤ, env j = (env m + 1) * k := by
  obtain ⟨h0, k, hk⟩ := h
  have hj : env j = 2 * env n := by simpa [evalWithPowers] using hj.2.2
  exact ⟨h0, 2 * k, by rw [hj, show env n = _ from hk]; push_cast; ring⟩

theorem PowerDerivativeLaws.evalWithPowers_two_mul_parameter (_ : PowerDerivativeLaws I P) {w : 𝕜}
    (hj : ConditionHoldsWithPowers I P env (.eq (.var j) (.app2 .mul (.int 2) (.var n)))) (hnx : n ≠ x := by decide) :
    evalWithPowers I P (Function.update env x w) (.app2 .mul (.int 2) (.var n)) = env j := by
  have hj : env j = 2 * env n := by simpa [evalWithPowers] using hj.2.2
  simp [evalWithPowers, hnx, hj]

/-- `j` is a multiple of `m + 1` if `n` is and `j / n` is an integer. -/
theorem PowerDerivativeLaws.int_multiple_of_succ_of_ratio_int (K : PowerDerivativeLaws I P)
    (h : env m + 1 ≠ 0 ∧ ∃ k : ℤ, evalWithPowers I P env (.var n) = (env m + 1) * k)
    (hj : ConditionHoldsWithPowers I P env (.int (.app2 .mul (.var j) (.pow (.var n) (.int (-1)))))) :
    env m + 1 ≠ 0 ∧ ∃ k : ℤ, env j = (env m + 1) * k := by
  obtain ⟨h0, k, hk⟩ := h
  have hn := K.env_ne_zero_of_int_div_condition hj
  obtain ⟨-, i, hi⟩ := hj
  have hi := (I.toInt?_eq _ _).1 hi
  simp only [evalWithPowers, Int.cast_one, Int.cast_neg, K.pow_neg_one] at hi hk
  refine ⟨h0, k * i, ?_⟩
  have : env j = env n * i := by rw [← hi]; field_simp
  rw [this, hk]
  push_cast
  ring

/-- `x ^ (m + 1) = y`. -/
theorem EqualValues.power_succ_self (hmx : m ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (P.pow v (env m + 1)))
      (.pow (.var x) (.app2 .add (.var m) (.int 1))) (.var x) :=
  fun _ => ⟨trivial, by simp [evalWithPowers, hmx]⟩

/-- `x ^ j = y ^ (p / (m + 1))`, where `p` is another way to write `j`. -/
theorem EqualValues.power_of_succ_power_substitution (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (hv : P.powDefined v (env m + 1))
    (hk : env m + 1 ≠ 0 ∧ ∃ k : ℤ, env j = (env m + 1) * k)
    (hd : DefinedWithPowers I P (Function.update env x (P.pow v (env m + 1))) p)
    (hp : evalWithPowers I P (Function.update env x (P.pow v (env m + 1))) p = env j)
    (hjx : j ≠ x := by decide) (hmx : m ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (P.pow v (env m + 1)))
      (.pow (.var x) (.var j)) (.pow (.var x) (.app2 .mul p (.pow (.app2 .add (.var m)
        (.int 1)) (.int (-1))))) := by
  intro _
  obtain ⟨h0, k, hk⟩ := hk
  have h := (A.mul_int v _ k hv).2
  have d := K.int_defined _ k (A.ne_zero _ _ hv)
  have e : (env m + 1) * k * (env m + 1)⁻¹ = k := by field_simp
  refine ⟨⟨trivial, ⟨hd, ⟨trivial, trivial⟩, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => ?_⟩⟩,
    .inr ?_⟩, ?_⟩
  · simpa [evalWithPowers, hmx] using h0
  · simp only [evalWithPowers, hp, hk, Function.update_self, Function.update_of_ne hmx, Int.cast_one,
      Int.cast_neg, K.pow_neg_one, e]
    exact d
  · simp only [evalWithPowers, hp, hk, Function.update_self, Function.update_of_ne hmx,
      Function.update_of_ne hjx, Int.cast_one, Int.cast_neg, K.pow_neg_one, e, K.pow_int, h]

/-- `∫ F dx = (1/(m + 1)) · (∫ H dy)[y = x ^ (m + 1)]`, where `F = H(x ^ (m + 1)) · x ^ m`. -/
theorem substitutionHoldsForAllExponents_power_succ (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (m : String)
    {x N : String} {cs : List Condition} {F H : Expr}
    (ho : (Expr.pow (.var x) (.var m)).occurs F = true)
    (hm : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env m + 1 ≠ 0)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ v, P.powDefined v (env m + 1) →
      EqualValuesUpToFactor I P (P.pow v (env m)) (Function.update env x v)
        (Function.update env x (P.pow v (env m + 1))) F H)
    (hmx : m ≠ x := by decide) (hNx : N ≠ x := by decide) (hmN : m ≠ N := by decide) :
    SubstitutionHoldsForAllExponents I P x cs F
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .add (.var m) (.int 1)) (.int (-1))))
        (.var N)) [(N, H)]
      [(N, .pow (.var x) (.app2 .add (.var m) (.int 1)))] := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hd =>
    ⟨(env m + 1)⁻¹, (env m + 1) * P.pow t (env m), ?_⟩
  have hm0 := hm env hcs
  have hp : ∀ v, DefinedWithPowers I P (Function.update env x v) F → P.powDefined v (env m) := fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers, hmx] using (definedWithPowers_of_occurs rfl F ho).1 hv
  have hs : ∀ v, P.powDefined v (env m) → P.powDefined v (env m + 1) := fun v hv =>
    K.defined_of_eq_add_int 1 hv (by push_cast; ring)
  have hv : ∀ v, evalWithPowers I P (Function.update env x v) (.pow (.var x) (.app2 .add (.var m) (.int 1)))
    =
      P.pow v (env m + 1) := fun v => by simp [evalWithPowers, hmx]
  have ht := hp t hd.self_of_nhds
  have hsd := K.hasStrictDerivAt (hs t ht)
  rw [add_sub_cancel_right] at hsd
  simp only [hv]
  refine ⟨hd.mono fun v hv => ?_, hsd, mul_ne_zero hm0 (A.ne_zero _ _ ht),
    hd.mono fun v hv => (h env hcs v (hs v (hp v hv)) hv).1, ?_, fun Φ v => ?_⟩
  · simpa [DefinedWithPowers, evalWithPowers, hmx] using hs v (hp v hv)
  · rw [(h env hcs t (hs t ht) hd.self_of_nhds).2]
    field_simp
  · simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hmx, hNx, hmN, hm0, K.pow_neg_one]

end OSR.FractionalPower
