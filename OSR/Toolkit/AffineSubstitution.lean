module

public import OSR.Toolkit.CarriedIntegrand
import Mathlib.Data.String.Basic
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# The substitution `y = a + b x`

`substitutionHoldsForAllExponents_affine` and `substitutionHoldsForAllExponents_affine_pow` prove
`∫ F dx = (1/b) · (∫ H dy)[y = a + b x]` and `∫ F dx = (1/b ^ (m + 1)) · (∫ H dy)[y = a + b x]`
where `F` is not literally `H(a + b x)`: the other linear and quadratic factors of `F` are rewritten
in `y`.  In the second form a factor `(e + f x) ^ m` with an integer `m` becomes
`(b e - a f + f y) ^ m`, which is `b ^ m` times as large.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {A B env : String → 𝕜} {v w : 𝕜} {x n m : String} {F H C e h : Expr}

/-- A parameter that a condition gives as an expression without `x`. -/
theorem EqualValues.var_of_eq (hk : ConditionHoldsWithPowers I P env (.eq (.var n) h)) (hnx : n ≠ x := by decide)
    (hA : A = Function.update env x v) (hd : DefinedWithPowers I P B h)
    (he : evalWithPowers I P B h = evalWithPowers I P env h) : EqualValues I P A B (.var n) h := by
  subst hA
  have := hk.2.2
  exact fun _ => ⟨hd, by rw [he, ← this]; simp [evalWithPowers, hnx]⟩

theorem EqualValues.one_mul (ha : EqualValues I P A B e h) : EqualValues I P A B e (.app2 .mul (.int 1) h) :=
  fun hd => by
    obtain ⟨d, e⟩ := ha hd
    exact ⟨⟨trivial, d⟩, by simpa [evalWithPowers] using e⟩

/-- `(e + f x) ^ m = (b (e + f x)) ^ m / b ^ m` for an integer `m`. -/
theorem EqualValuesUpToFactor.scaled_pow (K : PowerDerivativeLaws I P) {b : 𝕜} (hb : b ≠ 0)
    (hk : ConditionHoldsWithPowers I P env (.int (.var m)))
    (hA : A = Function.update env x v) (hB : B = Function.update env x w)
    (he : DefinedWithPowers I P B h ∧ evalWithPowers I P B h = b * evalWithPowers I P A e) (hmx : m ≠ x := by decide) :
    EqualValuesUpToFactor I P ((P.pow b (env m + 1))⁻¹ * b) A B (.pow e (.var m)) (.pow h (.var m)) := by
  subst hA
  subst hB
  obtain ⟨-, k, hk⟩ := hk
  have hk : env m = k := (I.toInt?_eq _ _).1 hk
  rintro ⟨-, -, d⟩
  have h0 : evalWithPowers I P (Function.update env x v) e ≠ 0 :=
    K.ne_zero _ _ (d.resolve_left (by simp [Expr.closed]))
  refine ⟨⟨he.1, trivial, .inr ?_⟩, ?_⟩
  · simp only [evalWithPowers, Function.update_of_ne hmx, hk, he.2]
    exact K.int_defined _ _ (mul_ne_zero hb h0)
  · simp only [evalWithPowers, Function.update_of_ne hmx, hk, he.2]
    rw [K.pow_int, K.pow_int, show (k : 𝕜) + 1 = ((k + 1 : ℤ) : 𝕜) by push_cast; rfl, K.pow_int,
      mul_zpow, zpow_add_one₀ hb]
    field_simp

section leaves

variable {a b c d f g u : String} {α : 𝕜}

/-- `a + b x = y`. -/
theorem EqualValues.of_linear_substitution (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (env a + env b * v))
      (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) (.var x) :=
  fun _ => ⟨trivial, by simp [evalWithPowers, hax, hbx]⟩

/-- `x = (y - a) / b`. -/
theorem EqualValues.var_of_affine_substitution (K : PowerDerivativeLaws I P) (hb : env b ≠ 0) (hax : a ≠ x := by decide)
    (hbx : b ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (env a + env b * v)) (.var x)
      (.app2 .mul (.app2 .add (.var x) (.app2 .mul (.int (-1)) (.var a))) (.pow (.var b) (.int
        (-1)))) :=
  fun _ => ⟨by simp [DefinedWithPowers, evalWithPowers, hbx, hb], by
    simp [evalWithPowers, hax, hbx, K.pow_neg_one]; field_simp⟩

/-- `c + d x = (b c - a d) / b + d y / b`. -/
theorem EqualValues.linear_of_affine_substitution (K : PowerDerivativeLaws I P) (hb : env b ≠ 0) (hax : a ≠ x := by decide)
    (hbx : b ≠ x := by decide) (hcx : c ≠ x := by decide) (hdx : d ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (env a + env b * v)) (.app2 .add
      (.var c) (.app2 .mul (.var d) (.var x)))
      (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var b) (.var c))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.var d))) (.pow (.var b) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var d) (.var x)) (.pow (.var b) (.int (-1))))) :=
  fun _ => ⟨by simp [DefinedWithPowers, evalWithPowers, hbx, hb], by
    simp [evalWithPowers, hax, hbx, hcx, hdx, K.pow_neg_one]; field_simp; ring⟩

/-- `c + d x = u y / b` where `u` is a parameter with `b c = a u` and `b d = b u`. -/
theorem EqualValues.proportional_linear_of_affine_substitution (K : PowerDerivativeLaws I P) (hb : env b ≠ 0) (h₁ : env c * α = env u * env a)
    (h₂ : env d * α = env u * env b) (hα : env g = α) (h0 : α ≠ 0) (hax : a ≠ x := by decide)
    (hbx : b ≠ x := by decide) (hcx : c ≠ x := by decide) (hdx : d ≠ x := by decide)
    (hux : u ≠ x := by decide) (hgx : g ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (env a + env b * v)) (.app2 .add
      (.var c) (.app2 .mul (.var d) (.var x)))
      (.app2 .mul (.app2 .mul (.var u) (.var x)) (.pow (.var g) (.int (-1)))) := by
  subst hα
  refine fun _ => ⟨by simp [DefinedWithPowers, evalWithPowers, hgx, h0], ?_⟩
  simp only [evalWithPowers, Function.update_self, Function.update_of_ne hcx, Function.update_of_ne hdx,
    Function.update_of_ne hux, Function.update_of_ne hgx, Int.cast_neg, Int.cast_one, K.pow_neg_one]
  field_simp
  linear_combination -h₁ - v * h₂

/-- The quadratic with vertex `-a/b`, in `y`. -/
theorem EqualValues.quadratic_of_affine_substitution (K : PowerDerivativeLaws I P) (hb : env b ≠ 0) {s : Expr}
    (hs : DefinedWithPowers I P (Function.update env x (env a + env b * v)) s)
    (h₁ : 2 * env a * env d = env c * env b)
    (h₂ : evalWithPowers I P (Function.update env x (env a + env b * v)) s =
      env d * env a ^ 2 - env c * env a * env b + env f * env b ^ 2)
    (hbx : b ≠ x := by decide) (hcx : c ≠ x := by decide)
    (hdx : d ≠ x := by decide) (hfx : f ≠ x := by decide) :
    EqualValues I P (Function.update env x v) (Function.update env x (env a + env b * v))
      (.app2 .add (.app2 .add (.var f) (.app2 .mul (.var c) (.var x)))
        (.app2 .mul (.var d) (.pow (.var x) (.int 2))))
      (.app2 .add (.app2 .mul s (.pow (.pow (.var b) (.int 2)) (.int (-1))))
        (.app2 .mul (.app2 .mul (.var d) (.pow (.pow (.var b) (.int 2)) (.int (-1))))
          (.pow (.var x) (.int 2)))) := by
  refine fun _ => ⟨by simp [DefinedWithPowers, evalWithPowers, hbx, hb, hs, K.pow_ofNat], ?_⟩
  simp only [evalWithPowers] at h₂ ⊢
  rw [h₂]
  simp only [Function.update_self, Function.update_of_ne hbx, Function.update_of_ne hcx,
    Function.update_of_ne hdx, Function.update_of_ne hfx, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, K.pow_neg_one, K.pow_ofNat]
  field_simp
  linear_combination (env a + env b * v) * h₁

/-- `(c + d x) ^ m = (b c - a d + d y) ^ m / b ^ m`. -/
theorem EqualValuesUpToFactor.linear_pow_of_affine_substitution (K : PowerDerivativeLaws I P) (hb : env b ≠ 0)
    (hk : ConditionHoldsWithPowers I P env (.int (.var m))) (hax : a ≠ x := by decide)
    (hbx : b ≠ x := by decide) (hcx : c ≠ x := by decide) (hdx : d ≠ x := by decide)
    (hmx : m ≠ x := by decide) :
    EqualValuesUpToFactor I P ((P.pow (env b) (env m + 1))⁻¹ * env b) (Function.update env x v)
      (Function.update env x (env a + env b * v)) (.pow (.app2 .add (.var c) (.app2 .mul (.var d)
        (.var x))) (.var m))
      (.pow (.app2 .add (.app2 .add (.app2 .mul (.var b) (.var c))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.var d)))
        (.app2 .mul (.var d) (.var x))) (.var m)) :=
  .scaled_pow K hb hk rfl rfl
    ⟨by simp [DefinedWithPowers], by simp [evalWithPowers, hax, hbx, hcx, hdx]; ring⟩ hmx

/-- `x ^ m = (y - a) ^ m / b ^ m`. -/
theorem EqualValuesUpToFactor.var_pow_of_affine_substitution (K : PowerDerivativeLaws I P) (hb : env b ≠ 0)
    (hk : ConditionHoldsWithPowers I P env (.int (.var m))) (hax : a ≠ x := by decide) (hmx : m ≠ x := by decide) :
    EqualValuesUpToFactor I P ((P.pow (env b) (env m + 1))⁻¹ * env b) (Function.update env x v)
      (Function.update env x (env a + env b * v)) (.pow (.var x) (.var m))
      (.pow (.app2 .add (.var x) (.app2 .mul (.int (-1)) (.var a))) (.var m)) :=
  .scaled_pow K hb hk rfl rfl ⟨by simp [DefinedWithPowers], by simp [evalWithPowers, hax]⟩ hmx

end leaves

/-- `∫ F dx = C · (∫ H dy)[y = a + b x]`, where `F = H(a + b x) · C b`. -/
theorem substitutionHoldsForAllExponents_affine_const [CompleteSpace 𝕜] (a b : String) {N : String}
    {cs : List Condition}
    (hC : ∀ (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜), env b ≠ 0 →
      (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      DefinedWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [N]
        [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] Φ x v) C ∧
      evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [N]
        [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] Φ x v) C = evalWithPowers I P env C)
    (hb : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0 → ∀ v,
      EqualValuesUpToFactor I P (evalWithPowers I P env C * env b) (Function.update env x v)
        (Function.update env x (env a + env b * v)) F H)
    (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hNx : N ≠ x := by decide) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul C (.var N)) [(N, H)]
      [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hd => ⟨evalWithPowers I P env C, env b, ?_⟩
  have hv : ∀ v, evalWithPowers I P (Function.update env x v)
      (.app2 .add (.var a) (.app2 .mul (.var b) (.var x))) = env a + env b * v :=
    fun v => by simp [evalWithPowers, hax, hbx]
  simp only [hv]
  refine ⟨.of_forall fun v => ⟨trivial, trivial, trivial⟩, ?_, hb env hcs,
    hd.mono fun v hv => (h env hcs (hb env hcs) v hv).1, ?_, fun Φ v => ?_⟩
  · simpa using ((hasStrictDerivAt_id t).const_mul (env b)).const_add (env a)
  · rw [(h env hcs (hb env hcs) t hd.self_of_nhds).2]
    ring
  · obtain ⟨d, e⟩ := hC env Φ v (hb env hcs) hcs
    refine ⟨⟨d, trivial⟩, ?_⟩
    simp only [evalWithPowers] at e ⊢
    rw [e]
    simp [evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hNx, hax, hbx]

/-- `∫ F dx = (1/b) · (∫ H dy)[y = a + b x]`, where `F = H(a + b x)`. -/
theorem substitutionHoldsForAllExponents_affine [CompleteSpace 𝕜] (K : PowerDerivativeLaws I P) (a b : String)
    {N : String} {cs : List Condition}
    (hb : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0 → ∀ v,
      EqualValues I P (Function.update env x v) (Function.update env x (env a + env b * v)) F H)
    (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hNx : N ≠ x := by decide)
    (hbN : b ≠ N := by decide) :
    SubstitutionHoldsForAllExponents I P x cs F
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var b) (.int (-1)))) (.var N)) [(N, H)]
      [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] :=
  substitutionHoldsForAllExponents_affine_const a b
    (fun env Φ v hb _ => by simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, hbx, hbN, hb]) hb
    (fun env hcs hb v hv => by
      obtain ⟨d, e⟩ := h env hcs hb v hv
      exact ⟨d, by simp [evalWithPowers, K.pow_neg_one, hb, e]⟩) hax hbx hNx

/-- `∫ F dx = (1/b ^ (m + 1)) · (∫ H dy)[y = a + b x]`, where `F = H(a + b x) / b ^ m`. -/
theorem substitutionHoldsForAllExponents_affine_pow [CompleteSpace 𝕜] (K : PowerDerivativeLaws I P) (a b m : String)
    {N : String} {cs : List Condition}
    (hb : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0)
    (hm : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ConditionHoldsWithPowers I P env (.int (.var m)))
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → env b ≠ 0 → ∀ v,
      EqualValuesUpToFactor I P ((P.pow (env b) (env m + 1))⁻¹ * env b) (Function.update env x v)
        (Function.update env x (env a + env b * v)) F H)
    (hax : a ≠ x := by decide) (hbx : b ≠ x := by decide) (hNx : N ≠ x := by decide)
    (hbN : b ≠ N := by decide) (hmx : m ≠ x := by decide) (hmN : m ≠ N := by decide) :
    SubstitutionHoldsForAllExponents I P x cs F
      (.app2 .mul (.app2 .mul (.int 1)
        (.pow (.pow (.var b) (.app2 .add (.var m) (.int 1))) (.int (-1)))) (.var N)) [(N, H)]
      [(N, .app2 .add (.var a) (.app2 .mul (.var b) (.var x)))] :=
  substitutionHoldsForAllExponents_affine_const a b
    (fun env Φ v hb hcs => by
      obtain ⟨-, k, hk⟩ := hm env hcs
      have hk : env m = k := (I.toInt?_eq _ _).1 hk
      have hd : P.powDefined (env b) (env m + 1) :=
        K.defined_of_eq_add_int 1 (K.int_defined _ k hb) (by rw [hk]; push_cast; ring)
      have h0 : P.pow (env b) (env m + 1) ≠ 0 := by
        rw [show env m + 1 = ((k + 1 : ℤ) : 𝕜) by rw [hk]; push_cast; ring, K.pow_int]
        exact zpow_ne_zero _ hb
      simp [DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, hbx, hbN, hmx, hmN, hd, h0]) hb
    (fun env hcs hb v => by
      have := h env hcs hb v
      simpa [evalWithPowers, K.pow_neg_one] using this) hax hbx hNx

end OSR.FractionalPower
