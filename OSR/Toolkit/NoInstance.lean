module

public import OSR.HeadSemantics

/-!
Rules with no instance over ℝ.

`CalculusRule.NoRealInstance hs r` says that no real values of the parameters satisfy the conditions of
`r` while its integrand is defined around a point, neither with integer powers (v1) nor under
`fractional_powers/1`.  Every real statement about such a rule is empty, so
`data/no-instance.tsv` lists it and the exporter takes no proof there.

Both readings of a power are special cases of `PowerExtension.realWeak` (`CalculusRule.noRealInstance_of`), so
one argument about `ConditionHoldsWithPowers` and `DefinedWithPowers` settles both, if no condition is a predicate.
-/

@[expose] public section

namespace OSR.Calculus

open OSR OSR.FractionalPower Filter Topology

/-- No instance of `r` over ℝ, for every meaning of its functions that gives the heads `hs`
(`[]` if it uses none) their registered meaning. -/
def CalculusRule.NoRealInstance (hs : List HeadSemantics) (r : CalculusRule) : Prop :=
  ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs →
    (∀ env : String → ℝ, (∀ c ∈ r.conditions, c.Holds (FieldInterpretation.real.withHeadInterpretation E) env) → ∀ t : ℝ,
      ¬ ∀ᶠ v in 𝓝 t, Defined (FieldInterpretation.real.withHeadInterpretation E) (Function.update env r.x v) r.body) ∧
    ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) → ∀ t : ℝ,
        ¬ ∀ᶠ v in 𝓝 t,
          DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env r.x v) r.body

/-- The conditions of `r` contradict each other over ℂ, for every meaning of its functions that
gives the heads `hs` their registered meaning. -/
def CalculusRule.NoComplexInstance (hs : List HeadSemantics) (r : CalculusRule) : Prop :=
  ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ env : String → ℂ,
    (¬ ∀ c ∈ r.conditions, c.Holds (FieldInterpretation.complex.withHeadInterpretation E) env) ∧
      ¬ ∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c

/-- Real powers, defined where they are in v1 or under `fractional_powers/1`. -/
noncomputable def _root_.OSR.FractionalPower.PowerExtension.realDefinedAtZeroNaturalPowers (E : HeadInterpretation ℝ) :
    PowerExtension (FieldInterpretation.real.withHeadInterpretation E) where
  pow u p := u ^ p
  powDefined u p := 0 < u ∨ ∃ k : ℤ, p = k ∧ (k < 0 → u ≠ 0)

@[simp] theorem realDefinedAtZeroNaturalPowers_pow (E : HeadInterpretation ℝ) (u p : ℝ) : (PowerExtension.realDefinedAtZeroNaturalPowers E).pow u p = u ^ p := rfl

@[simp] theorem realDefinedAtZeroNaturalPowers_powDefined_iff (E : HeadInterpretation ℝ) (u p : ℝ) :
    (PowerExtension.realDefinedAtZeroNaturalPowers E).powDefined u p ↔ 0 < u ∨ ∃ k : ℤ, p = k ∧ (k < 0 → u ≠ 0) := Iff.rfl

section Transfer

variable (E : HeadInterpretation ℝ) (env : String → ℝ)

theorem evalWithPowers_realDefinedAtZeroNaturalPowers (e : Expr) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env e =
        evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e ∧
      evalArgumentsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env e =
        evalArgumentsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e := by
  induction e with
  | app1 op a ih => cases op <;> simp [evalWithPowers, evalArgumentsWithPowers, ih.1]
  | app2 op a b iha ihb => cases op <;> simp [evalWithPowers, evalArgumentsWithPowers, iha.1, ihb.1]
  | pow a e iha ihe =>
    refine ⟨?_, by simp [evalArgumentsWithPowers]⟩
    simp only [evalWithPowers, iha.1, ihe.1]
    rfl
  | const c => cases c; simp [evalWithPowers, evalArgumentsWithPowers]
  | _ => simp_all [evalWithPowers, evalArgumentsWithPowers]

theorem definedWithPowers_realDefinedAtZeroNaturalPowers (e : Expr) :
    (DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e →
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env e) ∧
      (DefinedArgumentsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env e →
        DefinedArgumentsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env e) := by
  have hv := fun e => (evalWithPowers_realDefinedAtZeroNaturalPowers E env e).1
  have ha := fun e => (evalWithPowers_realDefinedAtZeroNaturalPowers E env e).2
  induction e with
  | app1 op a ih =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    cases op <;> simp only [DefinedWithPowers, hv] <;> tauto
  | app2 op a b iha ihb =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    cases op <;> simp only [DefinedWithPowers, hv] <;> tauto
  | pow a e iha ihe =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    simp only [DefinedWithPowers, hv]
    rintro ⟨h1, h2, h⟩
    refine ⟨iha.1 h1, ihe.1 h2, h.imp id fun h => ?_⟩
    rcases h with h | ⟨h, k, hk⟩
    · exact Or.inl h
    · exact Or.inr ⟨k, hk, fun _ => h⟩
  | cons a r iha ihr =>
    refine ⟨by simp [DefinedWithPowers], ?_⟩
    simp only [DefinedArgumentsWithPowers]
    tauto
  | nil => simp [DefinedWithPowers, DefinedArgumentsWithPowers]
  | var _ => simp [DefinedWithPowers, DefinedArgumentsWithPowers]
  | int _ => simp [DefinedWithPowers, DefinedArgumentsWithPowers]
  | const _ => simp [DefinedWithPowers, DefinedArgumentsWithPowers]
  | head s a iha =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    simp only [DefinedWithPowers, ha]; tauto
  | fn f a iha =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    simp only [DefinedWithPowers, ha]; tauto
  | bind s x b a ihb iha =>
    refine ⟨?_, by simp [DefinedArgumentsWithPowers]⟩
    simp only [DefinedWithPowers, ha]; tauto

theorem evalWithPowers_realDefinedAtZeroNaturalPowers_eq_eval (e : Expr) :
    (Defined (FieldInterpretation.real.withHeadInterpretation E) env e →
        evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env e =
          eval (FieldInterpretation.real.withHeadInterpretation E) env e) ∧
      (DefinedArguments (FieldInterpretation.real.withHeadInterpretation E) env e →
        evalArgumentsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env e =
          evalArguments (FieldInterpretation.real.withHeadInterpretation E) env e) :=
  evalWithPowers_eq_eval_and _ _ (fun u k => Real.rpow_intCast u k) env e

theorem definedWithPowers_realDefinedAtZeroNaturalPowers_of_defined (e : Expr) :
    (Defined (FieldInterpretation.real.withHeadInterpretation E) env e →
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env e) ∧
      (DefinedArguments (FieldInterpretation.real.withHeadInterpretation E) env e →
        DefinedArgumentsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env e) := by
  have hv := fun e => (evalWithPowers_realDefinedAtZeroNaturalPowers_eq_eval E env e).1
  have ha := fun e => (evalWithPowers_realDefinedAtZeroNaturalPowers_eq_eval E env e).2
  induction e with
  | app1 op a ih =>
    refine ⟨?_, by simp [DefinedArguments]⟩
    cases op <;> simp only [DefinedWithPowers, Defined] <;> intro h <;>
      first | exact ih.1 h | exact ⟨ih.1 h.1, by rw [hv a h.1]; exact h.2⟩
  | app2 op a b iha ihb =>
    refine ⟨?_, by simp [DefinedArguments]⟩
    cases op <;> simp only [DefinedWithPowers, Defined] <;> intro h <;>
      first
        | exact ⟨iha.1 h.1, ihb.1 h.2⟩
        | exact ⟨iha.1 h.1, ihb.1 h.2.1, by rw [hv b h.2.1]; exact h.2.2⟩
        | exact ⟨iha.1 h.1, ihb.1 h.2.1, by rw [hv a h.1, hv b h.2.1]; exact h.2.2⟩
  | pow a e iha ihe =>
    refine ⟨?_, by simp [DefinedArguments]⟩
    simp only [DefinedWithPowers, Defined]
    rintro ⟨h1, h2, n, hn, h⟩
    refine ⟨iha.1 h1, ihe.1 h2, Or.inr (Or.inr ⟨n, ?_, ?_⟩)⟩
    · rw [hv e h2]; exact (FieldInterpretation.toInt?_eq _ _ _).1 hn
    · rw [hv a h1]; exact h
  | cons a r iha ihr =>
    refine ⟨by simp [Defined], ?_⟩
    simp only [DefinedArgumentsWithPowers, DefinedArguments]
    tauto
  | nil => simp [Defined, DefinedArgumentsWithPowers]
  | var _ => simp [DefinedWithPowers, DefinedArguments]
  | int _ => simp [DefinedWithPowers, DefinedArguments]
  | const _ => simp [DefinedWithPowers, DefinedArguments]
  | head s a iha =>
    refine ⟨?_, by simp [DefinedArguments]⟩
    simp only [DefinedWithPowers, Defined]
    exact fun h => ⟨iha.2 h.1, by rw [ha a h.1]; exact h.2⟩
  | fn f a iha =>
    refine ⟨?_, by simp [DefinedArguments]⟩
    simp only [DefinedWithPowers, Defined]
    exact fun h => ⟨iha.2 h.1, by rw [ha a h.1]; exact h.2⟩
  | bind s x b a ihb iha =>
    refine ⟨?_, by simp [DefinedArguments]⟩
    simp only [DefinedWithPowers, Defined]
    exact fun h => ⟨iha.2 h.1, h.2.1, by rw [ha a h.1]; exact h.2.2⟩

/-- `c` is not about a function: it has no predicate.  Only then do both readings of a power
imply the weak one, as the functions of a predicate have a larger domain with weaker powers. -/
def _root_.OSR.Condition.withoutPredicates : Condition → Bool
  | .or c d => c.withoutPredicates && d.withoutPredicates
  | .pred _ _ _ _ => false
  | _ => true

theorem conditionHoldsWithPowers_realDefinedAtZeroNaturalPowers (c : Condition) (hp : c.withoutPredicates = true) :
    ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c →
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env c := by
  have hv := fun e => (evalWithPowers_realDefinedAtZeroNaturalPowers E env e).1
  have hd := fun e => (definedWithPowers_realDefinedAtZeroNaturalPowers E env e).1
  induction c with
  | or c d ihc ihd =>
    simp only [Condition.withoutPredicates, Bool.and_eq_true] at hp
    exact Or.imp (ihc hp.1) (ihd hp.2)
  | pred s x b a => simp [Condition.withoutPredicates] at hp
  | _ =>
    simp only [ConditionHoldsWithPowers, hv]
    first
      | exact fun h => ⟨hd _ h.1, hd _ h.2.1, h.2.2⟩
      | exact fun h => ⟨hd _ h.1, h.2⟩
      | exact hd _

theorem conditionHoldsWithPowers_realDefinedAtZeroNaturalPowers_of_holds (c : Condition) (hp : c.withoutPredicates = true) :
    c.Holds (FieldInterpretation.real.withHeadInterpretation E) env →
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env c := by
  have hv := fun e => (evalWithPowers_realDefinedAtZeroNaturalPowers_eq_eval E env e).1
  have hd := fun e => (definedWithPowers_realDefinedAtZeroNaturalPowers_of_defined E env e).1
  induction c with
  | or c d ihc ihd =>
    simp only [Condition.withoutPredicates, Bool.and_eq_true] at hp
    exact Or.imp (ihc hp.1) (ihd hp.2)
  | pred s x b a => simp [Condition.withoutPredicates] at hp
  | _ =>
    simp only [ConditionHoldsWithPowers, Condition.Holds]
    first
      | exact fun h => ⟨hd _ h.1, hd _ h.2.1, by rw [hv _ h.1, hv _ h.2.1]; exact h.2.2⟩
      | exact fun h => ⟨hd _ h.1, by rw [hv _ h.1]; exact h.2⟩
      | exact hd _

end Transfer

/-- One argument for both readings of a power. -/
theorem CalculusRule.noRealInstance_of_false_near_point {hs : List HeadSemantics} {r : CalculusRule}
    (h : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env c) →
      ∀ t : ℝ, (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E)
        (Function.update env r.x v) r.body) → False)
    (hp : ∀ c ∈ r.conditions, c.withoutPredicates = true := by decide) :
    r.NoRealInstance hs :=
  fun E hE =>
    ⟨fun env hc t ht => h E hE env
        (fun c hm => conditionHoldsWithPowers_realDefinedAtZeroNaturalPowers_of_holds E env c (hp c hm) (hc c hm)) t
        (ht.mono fun _ hv => (definedWithPowers_realDefinedAtZeroNaturalPowers_of_defined E _ _).1 hv),
      fun env hc t ht => h E hE env (fun c hm => conditionHoldsWithPowers_realDefinedAtZeroNaturalPowers E env c (hp c hm) (hc c hm)) t
        (ht.mono fun _ hv => (definedWithPowers_realDefinedAtZeroNaturalPowers E _ _).1 hv)⟩

/-- The conditions and the integrand at one point already contradict each other. -/
theorem CalculusRule.noRealInstance_of_false_at_point {hs : List HeadSemantics} {r : CalculusRule}
    (h : ∀ E : HeadInterpretation ℝ, ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env c) →
      ∀ t : ℝ, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E)
        (Function.update env r.x t) r.body → False)
    (hp : ∀ c ∈ r.conditions, c.withoutPredicates = true := by decide) :
    r.NoRealInstance hs :=
  noRealInstance_of_false_near_point (fun E _ env hc t ht => h E env hc t ht.self_of_nhds) hp

/-! ### Conditions that contradict each other -/

section Powers

variable (E : HeadInterpretation ℝ) (env : String → ℝ) (a : Expr)

@[simp ↓] theorem evalWithPowers_pow_natCast (n : ℕ) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.pow a (.int n)) =
      evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a ^ n := by
  simp only [evalWithPowers, realDefinedAtZeroNaturalPowers_pow, Int.cast_natCast]
  exact Real.rpow_natCast _ _

@[simp ↓] theorem evalWithPowers_pow_two_real :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.pow a (.int 2)) =
      evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a ^ 2 := evalWithPowers_pow_natCast E env a 2

@[simp ↓] theorem evalWithPowers_pow_four_real :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.pow a (.int 4)) =
      evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a ^ 4 := evalWithPowers_pow_natCast E env a 4

@[simp ↓] theorem evalWithPowers_pow_neg_one :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.pow a (.int (-1))) =
      (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a)⁻¹ := by
  simp only [evalWithPowers, realDefinedAtZeroNaturalPowers_pow, Int.cast_neg, Int.cast_one]
  exact Real.rpow_neg_one _

theorem definedWithPowers_pow_natCast_iff (n : ℕ) :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.pow a (.int n)) ↔
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a := by
  simp only [DefinedWithPowers, evalWithPowers, realDefinedAtZeroNaturalPowers_powDefined_iff, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, Or.inr (Or.inr ⟨n, by simp, fun h => by omega⟩)⟩⟩

@[simp ↓] theorem definedWithPowers_pow_two_iff_real :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.pow a (.int 2)) ↔
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a := definedWithPowers_pow_natCast_iff E env a 2

@[simp ↓] theorem definedWithPowers_pow_four_iff_real :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.pow a (.int 4)) ↔
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a := definedWithPowers_pow_natCast_iff E env a 4

@[simp ↓] theorem definedWithPowers_pow_neg_one_iff :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.pow a (.int (-1))) ↔
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a ∧
        evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env a ≠ 0 := by
  simp only [DefinedWithPowers, realDefinedAtZeroNaturalPowers_powDefined_iff, true_and]
  constructor
  · rintro ⟨h, ⟨-, n, hn, h0⟩ | h0 | ⟨k, hk, h0⟩⟩
    · have := (FieldInterpretation.toInt?_eq _ _ _).1 hn
      simp only [evalWithPowers] at this
      exact ⟨h, h0 (by exact_mod_cast (show (n : ℝ) < 0 by rw [← this]; norm_num))⟩
    · exact ⟨h, h0.ne'⟩
    · simp only [evalWithPowers] at hk
      exact ⟨h, h0 (by exact_mod_cast (show (k : ℝ) < 0 by rw [← hk]; norm_num))⟩
  · exact fun h => ⟨h.1, Or.inr (Or.inr ⟨-1, by simp [evalWithPowers], fun _ => h.2⟩)⟩

end Powers

/-! ### Signs of a quadratic -/

section Signs

variable {a b c d e x : ℝ}

/-- `d (1 - c² x²) ≤ 0` inside the interval if `d ≤ 0`. -/
theorem add_mul_sq_nonpos_of_sq_le_one (h : e = -(c ^ 2 * d)) (hd : d ≤ 0) (hx : (c * x) ^ 2 ≤ 1) :
    d + e * x ^ 2 ≤ 0 := by
  subst h; nlinarith [mul_nonneg (neg_nonneg.2 hd) (sub_nonneg.2 hx)]

/-- `d (1 - c² x²) ≤ 0` outside the interval if `d ≥ 0`. -/
theorem add_mul_sq_nonpos_of_one_le_sq (h : e = -(c ^ 2 * d)) (hd : 0 ≤ d) (hx : 1 ≤ (c * x) ^ 2) :
    d + e * x ^ 2 ≤ 0 := by
  subst h; nlinarith [mul_nonneg hd (sub_nonneg.2 hx)]

/-- `d (1 + c² x²) ≤ 0` if `d ≤ 0`. -/
theorem add_mul_sq_nonpos_of_nonpos (h : e = c ^ 2 * d) (hd : d ≤ 0) : d + e * x ^ 2 ≤ 0 := by
  subst h; nlinarith [mul_nonneg (neg_nonneg.2 hd) (sq_nonneg (c * x))]

theorem one_le_sq_of_inv_mem_Icc (h0 : x ≠ 0) (h1 : -1 ≤ x⁻¹) (h2 : x⁻¹ ≤ 1) : 1 ≤ x ^ 2 := by
  have h : x⁻¹ ^ 2 ≤ 1 := by nlinarith
  rw [inv_pow] at h
  have h3 : 0 < x ^ 2 := by positivity
  rcases inv_le_one_iff₀.1 h with h | h <;> linarith

/-- An exponent `n + 1/2` is not an integer. -/
theorem not_int_of_half {p s : ℝ} {n : ℤ} (h : p + s = n) (hs : 2 * s = 1 ∨ 2 * s = -1) (k : ℤ) :
    p ≠ k := by
  rintro rfl
  have h2 : (2 * s : ℝ) = 2 * n - 2 * k := by linear_combination 2 * h
  rcases hs with hs | hs <;> rw [hs] at h2
  · have : (1 : ℤ) = 2 * n - 2 * k := by exact_mod_cast h2
    omega
  · have : (-1 : ℤ) = 2 * n - 2 * k := by exact_mod_cast h2
    omega

end Signs

/-- `a² + b² = 0`, as a condition. -/
abbrev conditionSumOfSquaresIsZero (a b : String) : Condition :=
  .eq (.app2 .add (.pow (.var a) (.int 2)) (.pow (.var b) (.int 2))) (.int 0)

section

variable {E : HeadInterpretation ℝ} {env : String → ℝ}

theorem conditionSumOfSquaresIsZero_iff {a b : String} :
    ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (conditionSumOfSquaresIsZero a b) ↔
      env a = 0 ∧ env b = 0 := by
  have key : env a ^ 2 + env b ^ 2 = 0 ↔ env a = 0 ∧ env b = 0 :=
    ⟨fun h => ⟨by nlinarith [sq_nonneg (env a), sq_nonneg (env b)],
      by nlinarith [sq_nonneg (env a), sq_nonneg (env b)]⟩, by rintro ⟨h1, h2⟩; simp [h1, h2]⟩
  rw [← key]
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]

theorem conditionHolds_ne_zero_iff {a : String} :
    ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realDefinedAtZeroNaturalPowers E) env (.ne (.var a) (.int 0)) ↔
      env a ≠ 0 := by
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]

end

/-- `a² + b² = 0` with `a ≠ 0`. -/
theorem CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_left {hs : List HeadSemantics} {r : CalculusRule} (a b : String)
    (h : conditionSumOfSquaresIsZero a b ∈ r.conditions) (h' : .ne (.var a) (.int 0) ∈ r.conditions)
    (hp : ∀ c ∈ r.conditions, c.withoutPredicates = true := by decide) :
    r.NoRealInstance hs :=
  noRealInstance_of_false_near_point (fun _ _ _ hc _ _ => conditionHolds_ne_zero_iff.1 (hc _ h') (conditionSumOfSquaresIsZero_iff.1 (hc _ h)).1) hp

/-- `a² + b² = 0` with `b ≠ 0`. -/
theorem CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_right {hs : List HeadSemantics} {r : CalculusRule} (a b : String)
    (h : conditionSumOfSquaresIsZero a b ∈ r.conditions) (h' : .ne (.var b) (.int 0) ∈ r.conditions)
    (hp : ∀ c ∈ r.conditions, c.withoutPredicates = true := by decide) :
    r.NoRealInstance hs :=
  noRealInstance_of_false_near_point (fun _ _ _ hc _ _ => conditionHolds_ne_zero_iff.1 (hc _ h') (conditionSumOfSquaresIsZero_iff.1 (hc _ h)).2) hp

/-- `a² + b² = 0` with `b c - a d ≠ 0`. -/
theorem CalculusRule.noRealInstance_conditionSumOfSquaresIsZero_determinant {hs : List HeadSemantics} {r : CalculusRule} (a b c d : String)
    (h : conditionSumOfSquaresIsZero a b ∈ r.conditions)
    (h' : .ne (.app2 .add (.app2 .mul (.var b) (.var c))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var a)) (.var d))) (.int 0) ∈ r.conditions)
    (hp : ∀ c ∈ r.conditions, c.withoutPredicates = true := by decide) :
    r.NoRealInstance hs :=
  noRealInstance_of_false_near_point (hp := hp) fun _ _ env hc _ _ => by
    have h1 := conditionSumOfSquaresIsZero_iff.1 (hc _ h)
    have h2 := hc _ h'
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, h1] at h2

end OSR.Calculus
