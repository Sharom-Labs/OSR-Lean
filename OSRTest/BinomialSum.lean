module

public import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules002To038WithExplicitExpansions
public import OSR.Toolkit.PowersAsBinomialSums

@[expose] public section

/-!
# `osr1#binomial_sum`: worked and must-fail tests, and a rule with this head

* `exponent_zero`: the value for `p = 0` is 1, also for `u = w = 0`.
* `first_term_zero`: the value for `u = 0` and `p = 2` is `w^2`.
* `root_term`: with `w = b x^n` for `n = 1/2`, `b = 3`, and `x = 4`, the value for `u = 1` and
  `p = 2` is 49.
* `negative_exponent_not_defined`, `half_exponent_not_defined`: must fail for `p = -1` and for
  `p = 1/2`.
* `square_of_one_plus_root`: RUBI 1.1.3.1 #38 with `n = 1/2` and `p = 2`, in plain Mathlib terms.
  So its conditions can be met, and it says something for an exponent that is not an integer.
-/

namespace OSRTest.BinomialSum

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

variable {E : HeadInterpretation ℝ}

/-- The values `u = u₀`, `x = t`, `p = q`, `a = 1`, `b = b₀`, and `n = 1/2`. -/
noncomputable def values (u₀ b₀ t q : ℝ) : String → ℝ
  | "u" => u₀
  | "a" => 1
  | "b" => b₀
  | "x" => t
  | "p" => q
  | "n" => 1 / 2
  | _ => 0

theorem exponent_zero (hB : E.GivesMeaning Heads.binomialSum.sym binomialSumMeaning) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values 0 0 0 0)
      (.binomialSum (.var "u") (.var "x") (.var "p")) = 1 := by
  have h := (binomialSum_read (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) hB
    (ρ := values 0 0 0 0) (u := .var "u") (w := .var "x") (p := .var "p") (N := 0) trivial
    (by simp [evalWithPowers, values]) trivial trivial).2
  rw [h, pow_zero]

theorem first_term_zero (hB : E.GivesMeaning Heads.binomialSum.sym binomialSumMeaning) (t : ℝ) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values 0 0 t 2)
      (.binomialSum (.var "u") (.var "x") (.var "p")) = t ^ 2 := by
  have h := (binomialSum_read (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) hB
    (ρ := values 0 0 t 2) (u := .var "u") (w := .var "x") (p := .var "p") (N := 2) trivial
    (by simp [evalWithPowers, values]) trivial trivial).2
  rw [h]
  simp [evalWithPowers, values]

/-- `√4 = 2`, as a power. -/
theorem rpow_four_half : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
  rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem root_term (hB : E.GivesMeaning Heads.binomialSum.sym binomialSumMeaning) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values 1 3 4 2)
      (.binomialSum (.var "u") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p")) =
        49 := by
  have h := (binomialSum_read (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) hB
    (ρ := values 1 3 4 2) (u := .var "u")
    (w := .app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (p := .var "p") (N := 2) trivial
    (by simp [evalWithPowers, values]) trivial
    ⟨trivial, trivial, trivial, .inr (.inl (show (0 : ℝ) < 4 by norm_num))⟩).2
  rw [h]
  change ((1 : ℝ) + 3 * (4 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 49
  rw [rpow_four_half]
  norm_num

/-- `osr1#binomial_sum[u, x, p]` has no value unless `p` is a natural number. -/
theorem exists_nat_of_defined (hB : E.GivesMeaning Heads.binomialSum.sym binomialSumMeaning)
    {u₀ b₀ t q : ℝ} (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values u₀ b₀ t q)
      (.binomialSum (.var "u") (.var "x") (.var "p"))) : ∃ m : ℕ, (m : ℝ) = q :=
  (hB _).2.1 h.2

/-- Must fail: there is no value for `p = -1`. -/
theorem negative_exponent_not_defined (hB : E.GivesMeaning Heads.binomialSum.sym binomialSumMeaning)
    (u₀ b₀ t : ℝ) : ¬ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values u₀ b₀ t (-1))
      (.binomialSum (.var "u") (.var "x") (.var "p")) := fun h => by
  obtain ⟨m, hm⟩ := exists_nat_of_defined hB h
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  linarith

/-- Must fail: there is no value for `p = 1/2`. -/
theorem half_exponent_not_defined (hB : E.GivesMeaning Heads.binomialSum.sym binomialSumMeaning)
    (u₀ b₀ t : ℝ) : ¬ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (values u₀ b₀ t (1 / 2)) (.binomialSum (.var "u") (.var "x") (.var "p")) := fun h => by
  obtain ⟨m, hm⟩ := exists_nat_of_defined hB h
  have h₁ : ((2 * m : ℕ) : ℝ) = (1 : ℕ) := by
    push_cast
    linarith
  have h₂ : 2 * m = 1 := Nat.cast_injective h₁
  omega

open OSR.Rubi in
/-- `∫ (1 + √x)^2 dx = ∫ (1 + 2 √x + x) dx` at every `t > 0`. -/
theorem square_of_one_plus_root (hE : E.Admits HeadSemantics.real [Heads.binomialSum]) {t : ℝ}
    (ht : 0 < t) (Φ : ℝ → ℝ) (h : HasDerivAt Φ (1 + 2 * √t + t) t) :
    HasDerivAt Φ ((1 + √t) ^ 2) t := by
  have H := rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected_holds_real.2 E hE
  have hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update (values 0 1 0 2) "x" v) rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected.body := by
    filter_upwards [lt_mem_nhds ht] with v hv
    have hv₂ : 0 < 1 + v ^ (1 / 2 : ℝ) := by positivity
    refine ⟨⟨trivial, trivial, trivial, trivial, .inr (.inl hv)⟩, trivial, .inr (.inl ?_)⟩
    change 0 < 1 + 1 * v ^ (1 / 2 : ℝ)
    rwa [one_mul]
  have hcond : ∀ c ∈ rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values 0 1 0 2) c := by
    intro c hc
    simp only [rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨trivial, 2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by
        norm_num [evalWithPowers, values])⟩
    · exact ⟨trivial, trivial, .inl (by
        change ((0 : ℤ) : ℝ) < 2
        norm_num)⟩
  have value := (binomialSum_read (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E)
    (hE Heads.binomialSum (by simp) _ rfl) (ρ := Function.update (values 0 1 0 2) "x" t)
    (u := .var "a") (w := .app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (p := .var "p")
    (N := 2) trivial (by simp [evalWithPowers, values]) trivial
    ⟨trivial, trivial, trivial, .inr (.inl ht)⟩).2
  have key : (1 + 1 * t ^ (1 / 2 : ℝ)) ^ 2 = 1 + 2 * √t + t := by
    rw [one_mul, ← Real.sqrt_eq_rpow]
    linear_combination Real.sq_sqrt ht.le
  have := ((H (values 0 1 0 2) hcond t hd).2 (fun _ => Φ) (by
    intro i hi
    obtain rfl := List.mem_singleton.1 hi
    refine h.congr_deriv ?_
    change _ = evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update (values 0 1 0 2) "x" t) (.binomialSum (.var "a")
        (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))
    rw [value]
    exact key.symm)).2
  refine (this.congr_of_eventuallyEq (.of_forall fun v => ?_)).congr_deriv ?_
  · simp [rubi01_01_03_01Rule038BinomialPowerUnevaluatedCorrected, rubi01_01_03_01Rule038BinomialPowerUnevaluated, evalWithPowers, assignmentWithIntegralValues]
  change ((1 : ℝ) + 1 * t ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = (1 + √t) ^ 2
  rw [one_mul, ← Real.sqrt_eq_rpow]
  exact_mod_cast Real.rpow_natCast (1 + √t) 2

end OSRTest.BinomialSum
