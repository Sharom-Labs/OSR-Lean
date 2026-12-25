module

public import OSR.Rubi.Chapter01.Section01_01_01_04.ProofsRules047To050WithFunctionsInPlaceOfConstants
public import OSR.Rubi.Chapter01.Section01_04_02.ProofsRules005To029WithFunctionsInPlaceOfConstants
public import OSRTest.ArbitraryFunctions
public import OSRTest.Readings

@[expose] public section

/-!
# `osr1#rewrites`: worked and must-fail tests, and a rule with this condition

`square_root_of_rewritten_function` takes RUBI 1.1.1.4 #47 at `m = 1/2` and gives its statement for
every function `u` with `u(x) = 1 + 2 x`, in plain Mathlib terms.  The example uses it for
`u(x) = (x + 1)^2 - x^2`.  So the condition can be met, and the rule says something for an exponent
that is not an integer.

`square_root_of_function_defined_at_zero` does the same for RUBI 1.4.2 #5 and a `u` with `u(x) = 1 +
x^2` at `x ≠ 0`.  The form `1 + x^n` has no value at `x = 0`, and `u` has one there.  The rule says
nothing at `x = 0` and holds at every other point.  The must-fail tests after it take a `u` that
differs from the form at `x = 1`, and an `n = 1/2` with a `u` that is defined for `x < 0`.
-/

namespace OSRTest.Rewrites

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit OSRTest.Readings
  OSRTest.ArbitraryFunctions Filter Topology

theorem rewrites_square : Says rewritesMeaning
    [total fun x => (x + 1) ^ 2 - x ^ 2, total fun x => 1 + 2 * x] :=
  fun _ _ => .of_forall fun v => ⟨trivial, show (v + 1) ^ 2 - v ^ 2 = 1 + 2 * v by ring⟩

/-- `x / x` is `1` where it is defined. -/
theorem rewrites_quotient : Says rewritesMeaning [quotient, total fun _ => 1] :=
  fun _ h => h.mono fun _ hv => ⟨trivial, div_self hv⟩

/-- Must fail: the other way round, `x / x` has no value at `0`. -/
theorem not_rewrites_quotient : ¬ Says rewritesMeaning [total fun _ => 1, quotient] := fun h =>
  (h 0 (.of_forall fun _ => trivial)).self_of_nhds.1 rfl

/-- Must fail: `x` and `2 x` agree only at `0`. -/
theorem not_rewrites : ¬ Says rewritesMeaning [total fun x => x, total fun x => 2 * x] :=
    fun h => by
  have := (h 1 (.of_forall fun _ => trivial)).self_of_nhds.2
  norm_num [total] at this

/-- The parameters `u0 = 1`, `u1 = 2`, and `variableM = 1/2`. -/
noncomputable def linearParameters : String → ℝ
  | "u0" => 1
  | "u1" => 2
  | "m" => 1 / 2
  | _ => 0

/-- The functions `f "u"`, defined everywhere, with the meaning of `osr1#rewrites`. -/
noncomputable def functionValuesWithRewrites (f : String → ℝ → ℝ) : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(rewritesSymbol, rewritesMeaning)] with
    fn := fun n l => f n (l.headD 0), fnDefined := fun _ _ => True }

open OSR.Rubi in
/-- `∫ √(u(x)) dx = ∫ √(1 + 2 x) dx` at every `t` with `1 + 2 t > 0`, for a `u` with these
values. -/
theorem square_root_of_rewritten_function (u : ℝ → ℝ) (hu : ∀ v, u v = 1 + 2 * v) {t : ℝ}
    (ht : 0 < 1 + 2 * t) (Φ : ℝ → ℝ) (h : HasDerivAt Φ ((1 + 2 * t) ^ (1 / 2 : ℝ)) t) :
    HasDerivAt Φ (u t ^ (1 / 2 : ℝ)) t := by
  have hE : (functionValuesWithRewrites fun _ => u).Admits HeadSemantics.real [rewrites] := by
    intro s hs m hm
    obtain rfl := List.mem_singleton.1 hs
    obtain rfl := Option.some.inj hm
    intro fs xs
    simp [functionValuesWithRewrites, HeadInterpretation.ofList, lookupMeaning, rewrites, rewritesMeaning]
  have H := rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables_holds_real.2 (functionValuesWithRewrites fun _ => u) hE
  have hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation (functionValuesWithRewrites fun _ => u))
      (PowerExtension.realWithHeads (functionValuesWithRewrites fun _ => u))
      (Function.update linearParameters "x" v) rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables.body := by
    have hc : ContinuousAt (fun v : ℝ => 1 + 2 * v) t := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds ht)] with v hv
    have hv' : 0 < u v := by rw [hu]; exact hv
    simp [rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hv']
  have hcond : ∀ c ∈ rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (functionValuesWithRewrites fun _ => u))
        (PowerExtension.realWithHeads (functionValuesWithRewrites fun _ => u)) linearParameters c := by
    intro c hc
    obtain rfl := List.mem_singleton.1 hc
    refine ⟨trivial, ⟨⟨0, ⟨trivial, trivial⟩, trivial⟩,
      ⟨0, trivial, trivial, trivial⟩, trivial⟩, ?_⟩
    refine (hE rewrites List.mem_cons_self _ rfl _ _).2 fun _ _ => .of_forall fun v => ?_
    refine ⟨⟨trivial, trivial, trivial⟩, ?_⟩
    simp [evalWithPowers, evalArgumentsWithPowers, functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation, linearParameters, hu]
  have := ((H linearParameters hcond t hd).2 (fun _ => Φ) (by
    simpa [rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables, rubi01_01_01_04Rule047LinearPowerUnevaluated,
      evalWithPowers, linearParameters, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads] using h)).2
  simpa [rubi01_01_01_04Rule047LinearPowerUnevaluatedFunctionVariables, rubi01_01_01_04Rule047LinearPowerUnevaluated, evalWithPowers, evalArgumentsWithPowers, linearParameters,
    functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, assignmentWithIntegralValues] using this

/-- `∫ √((x + 1)^2 - x^2) dx = ∫ √(1 + 2 x) dx` at `x = 4`, where both integrands are 3. -/
example (Φ : ℝ → ℝ) (h : HasDerivAt Φ ((1 + 2 * 4 : ℝ) ^ (1 / 2 : ℝ)) 4) :
    HasDerivAt Φ ((((4 : ℝ) + 1) ^ 2 - 4 ^ 2) ^ (1 / 2 : ℝ)) 4 :=
  square_root_of_rewritten_function (fun x => (x + 1) ^ 2 - x ^ 2) (fun v => by ring) (by norm_num)
    Φ h

/-! ### A form with a symbolic power, away from `x = 0` -/

/-- The parameters `u0 = u1 = 1`, `un = n`, and `p = 1/2`. -/
noncomputable def powerParameters (n : ℝ) : String → ℝ
  | "u0" | "u1" => 1
  | "un" => n
  | "p" => 1 / 2
  | _ => 0

theorem admits_function_values_with_rewrites (f : String → ℝ → ℝ) :
    (functionValuesWithRewrites f).Admits HeadSemantics.real [rewrites] := by
  intro s hs m hm
  obtain rfl := List.mem_singleton.1 hs
  obtain rfl := Option.some.inj hm
  intro fs xs
  simp [functionValuesWithRewrites, HeadInterpretation.ofList, lookupMeaning, rewrites, rewritesMeaning]

open OSR.Rubi in
/-- The condition of RUBI 1.4.2 #5 for the function `u` and `1 + x^n`. -/
def FormOf (u : ℝ → ℝ) (n : ℝ) : Prop :=
  ∀ c ∈ rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables.conditions,
    ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation (functionValuesWithRewrites fun _ => u))
      (PowerExtension.realWithHeads (functionValuesWithRewrites fun _ => u)) (powerParameters n) c

open OSR.Rubi in
/-- In plain terms: near every point near which `x ≠ 0`, `x^n` is defined and `u(x) = 1 + x^n`. -/
theorem form_of_iff (u : ℝ → ℝ) (n : ℝ) : FormOf u n ↔
    ∀ t : ℝ, (∀ᶠ v in 𝓝 t, v ≠ 0) →
      ∀ᶠ v in 𝓝 t, (0 < v ∨ (v ≠ 0 ∧ ∃ k : ℤ, n = k)) ∧ u v = 1 + v ^ n := by
  have hR := admits_function_values_with_rewrites (fun _ => u) rewrites List.mem_cons_self _ rfl
  constructor
  · intro h t ht
    have h₁ := (hR _ _).1 (h _ List.mem_cons_self).2.2 t (ht.mono fun v hv => by
      simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation] using hv)
    exact h₁.mono fun v hv => by
      simpa [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, powerParameters] using hv
  · intro h c hc
    obtain rfl := List.mem_singleton.1 hc
    refine ⟨trivial, ⟨⟨1, ?_⟩, ⟨1, ?_⟩, trivial⟩, (hR _ _).2 fun t ht => ?_⟩
    · simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation]
    · simp [DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, powerParameters]
    · refine (h t (ht.mono fun v hv => ?_)).mono fun v hv => ?_
      · simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation] using hv
      · simpa [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads, powerParameters] using hv

/-- A `u` with the values `1 + x^2` at `x ≠ 0` meets the condition, whatever `u(0)` is. -/
theorem form_of_square {u : ℝ → ℝ} (hu : ∀ v, v ≠ 0 → u v = 1 + v ^ 2) : FormOf u 2 :=
  (form_of_iff u 2).2 fun _ ht => ht.mono fun v hv =>
    ⟨.inr ⟨hv, 2, by norm_num⟩, by rw [hu v hv, Real.rpow_two]⟩

open OSR.Rubi in
/-- `∫ √(u(x)) dx = ∫ √(1 + x^2) dx` at every `t ≠ 0`, for a `u` with these values at `x ≠ 0`. -/
theorem square_root_of_function_defined_at_zero (u : ℝ → ℝ) (hu : ∀ v, v ≠ 0 → u v = 1 + v ^ 2)
    {t : ℝ} (ht : t ≠ 0) (Φ : ℝ → ℝ) (h : HasDerivAt Φ ((1 + t ^ 2) ^ (1 / 2 : ℝ)) t) :
    HasDerivAt Φ (u t ^ (1 / 2 : ℝ)) t := by
  have H := reductionHoldsForAllExponents_excludedExpressionsNonzero.1 (rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables_holds_real.2
    (functionValuesWithRewrites fun _ => u) (admits_function_values_with_rewrites fun _ => u)).2
  have hd : ExcludedExpressionsNonzeroNear (FieldInterpretation.real.withHeadInterpretation (functionValuesWithRewrites fun _ => u))
      (PowerExtension.realWithHeads (functionValuesWithRewrites fun _ => u)) (powerParameters 2) "x" t
      rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables.body [.var "x"] := by
    filter_upwards [eventually_ne_nhds ht] with v hv
    have hv' : 0 < u v := by rw [hu v hv]; positivity
    refine ⟨?_, fun e he => ?_⟩
    · simp [rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hv']
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨trivial, by simpa [evalWithPowers] using hv⟩
  have := ((H (powerParameters 2) (form_of_square hu) t hd).2 (fun _ => Φ) (by
    simpa [rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables, rubi01_04_02Rule005BinomialPowerUnevaluated,
      evalWithPowers, powerParameters, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads] using h)).2
  simpa [rubi01_04_02Rule005BinomialPowerUnevaluatedFunctionVariables, rubi01_04_02Rule005BinomialPowerUnevaluated, evalWithPowers, evalArgumentsWithPowers, powerParameters,
    functionValuesWithRewrites, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, assignmentWithIntegralValues] using this

/-- `u(x) = x^2 + 1`, defined at `x = 0` as well, at `x = 1`. -/
example (Φ : ℝ → ℝ) (h : HasDerivAt Φ ((1 + 1 ^ 2 : ℝ) ^ (1 / 2 : ℝ)) 1) :
    HasDerivAt Φ (((1 : ℝ) ^ 2 + 1) ^ (1 / 2 : ℝ)) 1 :=
  square_root_of_function_defined_at_zero (fun x => x ^ 2 + 1) (fun v _ => add_comm _ _) one_ne_zero
    Φ h

/-- Must fail: a `u` that differs from `1 + x^2` at `x = 1` only. -/
theorem not_form_of_of_different_value {u : ℝ → ℝ} (hu : u 1 ≠ 1 + 1 ^ 2) : ¬ FormOf u 2 := fun h =>
  hu (by simpa using ((form_of_iff u 2).1 h 1 (eventually_ne_nhds one_ne_zero)).self_of_nhds.2)

/-- Must fail: the claim itself, for the `u` that is 5 at `x = 1` and `1 + x^2` elsewhere. -/
theorem not_square_root_of_different_value : ¬ ∀ Φ : ℝ → ℝ,
    HasDerivAt Φ ((1 + 1 ^ 2 : ℝ) ^ (1 / 2 : ℝ)) 1 → HasDerivAt Φ ((5 : ℝ) ^ (1 / 2 : ℝ)) 1 := by
  intro h
  have h₁ : HasDerivAt (fun x : ℝ => (1 + 1 ^ 2 : ℝ) ^ (1 / 2 : ℝ) * x)
      ((1 + 1 ^ 2 : ℝ) ^ (1 / 2 : ℝ)) 1 := by
    simpa only [mul_one] using (hasDerivAt_id' (1 : ℝ)).const_mul ((1 + 1 ^ 2 : ℝ) ^ (1 / 2 : ℝ))
  have h₂ : (1 + 1 ^ 2 : ℝ) ^ (1 / 2 : ℝ) < (5 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact h₂.ne (h₁.unique (h _ h₁))

/-- Must fail: `n = 1/2`.  `1 + x^n` has no value for `x < 0`, and `u` is defined there. -/
theorem not_form_of_square_root (u : ℝ → ℝ) : ¬ FormOf u (1 / 2) := fun h => by
  rcases ((form_of_iff u (1 / 2)).1 h (-1)
    (eventually_ne_nhds (by norm_num))).self_of_nhds.1 with h₁ | ⟨-, k, hk⟩
  · norm_num at h₁
  · have h₂ : (1 : ℝ) = 2 * k := by linarith
    have h₃ : (1 : ℤ) = 2 * k := by exact_mod_cast h₂
    omega

end OSRTest.Rewrites
