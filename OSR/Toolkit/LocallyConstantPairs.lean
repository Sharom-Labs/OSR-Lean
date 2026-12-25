module

public import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.WeightedIntegral

@[expose] public section

/-!
# Two integrals with locally constant factors

`InterpretationLaws.reductionHolds_of_two_locally_constant_factors` proves `∫ F dx = C · ∫ H₁ dx + K · ∫ H₂ dx`, where the logarithmic derivatives of
`C` and `K` are zero.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem InterpretationLaws.hasDerivAt_zero_of_logarithmic_derivative_zero (L : InterpretationLaws I P) {env : String → 𝕜} {C l : Expr} {x : 𝕜}
    (hl : symbolicLogarithmicDerivative C = some l) (h2 : ExpressionHasLogarithmicDerivative I P (Function.update env "x" x) C)
    (h3 : exprValue I P (Function.update env "x" x) l = 0) :
    TermIsDefined I P (Function.update env "x" x) C ∧
      HasDerivAt (fun v => exprValue I P (Function.update env "x" v) C) 0 x := by
  obtain ⟨h5, h6⟩ := hasLogarithmicDerivativeAsLeftFactorAt_symbolicLogarithmicDerivative L C l hl h2
  have := h6.deriv
  rw [h3, zero_mul] at this
  exact ⟨h5, by simpa only [Function.update_idem, Function.update_self] using this⟩

/-- The logarithmic derivative of `√U √V / D` is zero, where `D ^ 2 = k U V`. -/
theorem logarithmic_derivative_two_sqrt_div_eq_zero {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {U V D U' V' D' k : 𝕜} (U0 : U ≠ 0)
    (V0 : V ≠ 0) (D0 : D ≠ 0) (h : D ^ 2 = k * (U * V))
    (h' : 2 * D * D' = k * (U' * V + U * V')) :
    2⁻¹ * (U' * U⁻¹) + 2⁻¹ * (V' * V⁻¹) + -1 * (D' * D⁻¹) = 0 := by
  linear_combination (norm := (field_simp; ring))
    (U' * V + U * V') / (2 * U * V * D ^ 2) * h - 1 / (2 * D ^ 2) * h'

/-- **Two factors with the derivative zero**, for an integrand `F'` with the value of `F`. -/
theorem InterpretationLaws.reductionHolds_of_two_locally_constant_factors (L : InterpretationLaws I P) {cs : List Condition} {F F' C K H₁ H₂ : Expr} {n₁ n₂ : String}
    {zs : List (Expr × Expr)} (hB : RestrictedIntegrandHasValueAndPowers I P cs F F' zs) (l k : Expr)
    (hl : symbolicLogarithmicDerivative C = some l) (hk : symbolicLogarithmicDerivative K = some k) (hn₁ : n₁ ≠ "x") (hn₂ : n₂ ≠ "x")
    (hC : ∀ n ∈ [n₁, n₂], n ∉ C.varList) (hK : ∀ n ∈ [n₁, n₂], n ∉ K.varList)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
      (∀ z ∈ zs, P.powDefined (exprValue I P (Function.update env "x" x) z.1)
        (exprValue I P (Function.update env "x" x) z.2)) →
        (TermIsDefined I P (Function.update env "x" x) H₁ ∧ TermIsDefined I P (Function.update env "x" x) H₂) ∧
          (ExpressionHasLogarithmicDerivative I P (Function.update env "x" x) C ∧
            ExpressionHasLogarithmicDerivative I P (Function.update env "x" x) K) ∧
          (exprValue I P (Function.update env "x" x) l = 0 ∧ exprValue I P (Function.update env "x" x) k = 0) ∧
          exprValue I P (Function.update env "x" x) C * exprValue I P (Function.update env "x" x) H₁ +
            exprValue I P (Function.update env "x" x) K * exprValue I P (Function.update env "x" x) H₂ =
            exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F'
      (.app2 .add (.app2 .mul C (.var n₁)) (.app2 .mul K (.var n₂))) [(n₁, H₁), (n₂, H₂)] := by
  intro env hc t hF
  have hc' := L.allConditionsHold_of_conditions_with_heads hc
  have hF' : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F' :=
    hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  have h' : ∀ᶠ v in 𝓝 t, (TermIsDefined I P (Function.update env "x" v) H₁ ∧
      TermIsDefined I P (Function.update env "x" v) H₂) ∧
      (TermIsDefined I P (Function.update env "x" v) C ∧
        HasDerivAt (fun v => exprValue I P (Function.update env "x" v) C) 0 v) ∧
      (TermIsDefined I P (Function.update env "x" v) K ∧
        HasDerivAt (fun v => exprValue I P (Function.update env "x" v) K) 0 v) ∧
      exprValue I P (Function.update env "x" v) C * exprValue I P (Function.update env "x" v) H₁ +
        exprValue I P (Function.update env "x" v) K * exprValue I P (Function.update env "x" v) H₂ =
        exprValue I P (Function.update env "x" v) F' := hF'.eventually_nhds.mono fun v hv => by
    obtain ⟨b1, b2, b3⟩ := hB env hc' v hv
    obtain ⟨h1, ⟨c1, c2⟩, ⟨d1, d2⟩, e⟩ := h env hc' v b1 b3
    exact ⟨h1, L.hasDerivAt_zero_of_logarithmic_derivative_zero hl c1 d1, L.hasDerivAt_zero_of_logarithmic_derivative_zero hk c2 d2, e.trans b2.symm⟩
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨h'.mono fun v hv => ⟨⟨?_, trivial⟩, ⟨?_, trivial⟩⟩, ?_⟩⟩
  · have hi : i = (n₁, H₁) ∨ i = (n₂, H₂) := by simpa using hi
    rcases hi with rfl | rfl
    · exact h'.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.1.1
    · exact h'.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.1.2
  · exact (definedWithPowers_congr I P C (assignmentWithIntegralValues_eq_update_of_mem_varList hC)).2 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.2.1.1)
  · exact (definedWithPowers_congr I P K (assignmentWithIntegralValues_eq_update_of_mem_varList hK)).2 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.2.2.1.1)
  · have h1 := ((hΦ (n₁, H₁) (by simp)).const_mul (exprValue I P (Function.update env "x" t) C)).fun_add
      ((hΦ (n₂, H₂) (by simp)).const_mul (exprValue I P (Function.update env "x" t) K))
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, h'.self_of_nhds.2.2.2] at h1
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_const_of_hasDerivAt_zero (h'.mono fun v hv => hv.2.1.2),
      eventually_const_of_hasDerivAt_zero (h'.mono fun v hv => hv.2.2.1.2)] with v h2 h3
    simp only [evalWithPowers, List.map_cons, List.map_nil]
    rw [evalWithPowers_congr I P C (assignmentWithIntegralValues_eq_update_of_mem_varList hC), evalWithPowers_congr I P K (assignmentWithIntegralValues_eq_update_of_mem_varList hK),
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, h2, h3]
    simp [assignmentWithIntegralValues, Function.update_of_ne hn₁, Function.update_of_ne hn₂]

/-- `InterpretationLaws.reductionHolds_of_two_locally_constant_factors` for a difference of two integrals. -/
theorem InterpretationLaws.reductionHolds_of_two_locally_constant_factors_sub (L : InterpretationLaws I P) {cs : List Condition} {F F' C K H₁ H₂ : Expr}
    {n₁ n₂ : String} {zs : List (Expr × Expr)} (hB : RestrictedIntegrandHasValueAndPowers I P cs F F' zs) (l k : Expr)
    (hl : symbolicLogarithmicDerivative C = some l) (hk : symbolicLogarithmicDerivative K = some k) (hn₁ : n₁ ≠ "x") (hn₂ : n₂ ≠ "x")
    (hC : ∀ n ∈ [n₁, n₂], n ∉ C.varList) (hK : ∀ n ∈ [n₁, n₂], n ∉ K.varList)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) F) →
      (∀ z ∈ zs, P.powDefined (exprValue I P (Function.update env "x" x) z.1)
        (exprValue I P (Function.update env "x" x) z.2)) →
        (TermIsDefined I P (Function.update env "x" x) H₁ ∧ TermIsDefined I P (Function.update env "x" x) H₂) ∧
          (ExpressionHasLogarithmicDerivative I P (Function.update env "x" x) C ∧
            ExpressionHasLogarithmicDerivative I P (Function.update env "x" x) K) ∧
          (exprValue I P (Function.update env "x" x) l = 0 ∧ exprValue I P (Function.update env "x" x) k = 0) ∧
          exprValue I P (Function.update env "x" x) C * exprValue I P (Function.update env "x" x) H₁ -
            exprValue I P (Function.update env "x" x) K * exprValue I P (Function.update env "x" x) H₂ =
            exprValue I P (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents I P "x" cs F'
      (.app2 .add (.app2 .mul C (.var n₁)) (.app2 .mul (.int (-1)) (.app2 .mul K (.var n₂))))
      [(n₁, H₁), (n₂, H₂)] := by
  intro env hc t hF
  have hc' := L.allConditionsHold_of_conditions_with_heads hc
  have hF' : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) F' :=
    hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
  have h' := hF'.eventually_nhds.mono fun v hv => by
    obtain ⟨b1, b2, b3⟩ := hB env hc' v hv
    obtain ⟨h1, ⟨c1, c2⟩, ⟨d1, d2⟩, e⟩ := h env hc' v b1 b3
    exact And.intro h1 (And.intro (L.hasDerivAt_zero_of_logarithmic_derivative_zero hl c1 d1)
      (And.intro (L.hasDerivAt_zero_of_logarithmic_derivative_zero hk c2 d2) (e.trans b2.symm)))
  refine ⟨fun i hi => ?_, fun Φ hΦ =>
    ⟨h'.mono fun v hv => ⟨⟨?_, trivial⟩, trivial, ⟨?_, trivial⟩⟩, ?_⟩⟩
  · have hi : i = (n₁, H₁) ∨ i = (n₂, H₂) := by simpa using hi
    rcases hi with rfl | rfl
    · exact h'.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.1.1
    · exact h'.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.1.2
  · exact (definedWithPowers_congr I P C (assignmentWithIntegralValues_eq_update_of_mem_varList hC)).2 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.2.1.1)
  · exact (definedWithPowers_congr I P K (assignmentWithIntegralValues_eq_update_of_mem_varList hK)).2 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv.2.2.1.1)
  · have h1 := ((hΦ (n₁, H₁) (by simp)).const_mul (exprValue I P (Function.update env "x" t) C)).fun_sub
      ((hΦ (n₂, H₂) (by simp)).const_mul (exprValue I P (Function.update env "x" t) K))
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, h'.self_of_nhds.2.2.2] at h1
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [eventually_const_of_hasDerivAt_zero (h'.mono fun v hv => hv.2.1.2),
      eventually_const_of_hasDerivAt_zero (h'.mono fun v hv => hv.2.2.1.2)] with v h2 h3
    simp only [evalWithPowers, List.map_cons, List.map_nil]
    rw [evalWithPowers_congr I P C (assignmentWithIntegralValues_eq_update_of_mem_varList hC), evalWithPowers_congr I P K (assignmentWithIntegralValues_eq_update_of_mem_varList hK),
      (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, h2, h3]
    simp [assignmentWithIntegralValues, Function.update_of_ne hn₁, Function.update_of_ne hn₂, sub_eq_add_neg]


/-- The logarithmic derivative of `t / (√X √Y)` is zero, where `X Y = k t ^ 2`. -/
theorem logarithmic_derivative_div_two_sqrt_eq_zero {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {X Y t X' Y' t' k : 𝕜} (X0 : X ≠ 0)
    (Y0 : Y ≠ 0) (t0 : t ≠ 0) (h : X * Y = k * t ^ 2) (h' : X' * Y + X * Y' = 2 * k * t * t') :
    t' * t⁻¹ + -1 * (2⁻¹ * (X' * X⁻¹) + 2⁻¹ * (Y' * Y⁻¹)) = 0 := by
  linear_combination (norm := (field_simp; ring)) t' / (t * X * Y) * h - 1 / (2 * X * Y) * h'

end OSR.Toolkit
