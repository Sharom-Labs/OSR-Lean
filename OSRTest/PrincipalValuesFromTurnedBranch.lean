import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch

/-!
The turned branch cut: which value it gives on the old cut, a rule that mixes `√c`, `c ^ x`, and `ln c`, and rules that must
not pass the check.
-/

namespace OSRTest.PrincipalValuesFromTurnedBranch

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-! ## The direction of the turn

The cut is turned to the angle `π + δ`.  For `δ > 0` the point `-4` stays on the side of `+2 i`, its principal root.  For `δ < 0`
the cut would pass over it, and the root would be `-2 i`. -/

private theorem exp_half_pi (s : ℝ) (hs : s = 1 ∨ s = -1) :
    Complex.exp ((Real.log 4 + s * Real.pi * Complex.I) * 2⁻¹) = 2 * s * Complex.I := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [add_mul, Complex.exp_add, h4, show ((2 * Real.log 2 : ℝ) : ℂ) * 2⁻¹ = (Real.log 2 : ℝ) by push_cast; ring,
    ← Complex.ofReal_exp, Real.exp_log two_pos]
  rcases hs with rfl | rfl
  · rw [show (((1 : ℝ) : ℂ) * Real.pi * Complex.I) * 2⁻¹ = Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
    push_cast; ring
  · rw [show (((-1 : ℝ) : ℂ) * Real.pi * Complex.I) * 2⁻¹ = -Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_neg_pi_div_two_mul_I]
    push_cast; ring

private theorem turned_root (δ s : ℝ) (hs : s = 1 ∨ s = -1) (h1 : -Real.pi < s * Real.pi - δ) (h2 : s * Real.pi - δ ≤ Real.pi) :
    turnedPower δ (-4) 2⁻¹ = 2 * s * Complex.I := by
  have h4 : Complex.exp (Real.log 4 + s * Real.pi * Complex.I) = -4 := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by norm_num)]
    rcases hs with rfl | rfl
    · rw [Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I]; norm_num
    · rw [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, neg_mul, Complex.exp_neg_pi_mul_I]; norm_num
  have h : (-4 : ℂ) * turn δ = Complex.exp (Real.log 4 + s * Real.pi * Complex.I - δ * Complex.I) := by
    rw [sub_eq_add_neg, Complex.exp_add, h4, turn]
  have hl : Complex.log (-4 * turn δ) = Real.log 4 + s * Real.pi * Complex.I - δ * Complex.I := by
    have him : (Real.log 4 + s * Real.pi * Complex.I - δ * Complex.I : ℂ).im = s * Real.pi - δ := by
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
        Complex.mul_re]
      ring
    rw [h, Complex.log_exp (him ▸ h1) (him ▸ h2)]
  rw [turnedPower, Complex.cpow_def_of_ne_zero (mul_ne_zero (by norm_num) (turn_ne_zero δ)), hl, ← Complex.exp_add,
    ← exp_half_pi s hs]
  congr 1; ring

/-- `√(-4) = 2 i` for the cut that the transfer uses. -/
theorem turned_root_neg_four {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) : turnedPower δ (-4) 2⁻¹ = 2 * Complex.I := by
  have := turned_root δ 1 (.inl rfl) (by linarith) (by linarith)
  simpa using this

/-- The other direction gives the other root. -/
theorem turned_root_neg_four_of_neg {δ : ℝ} (h0 : δ < 0) (h1 : -Real.pi < δ) : turnedPower δ (-4) 2⁻¹ = -2 * Complex.I := by
  have := turned_root δ (-1) (.inr rfl) (by linarith) (by linarith [Real.pi_pos])
  simpa using this

/-! ## A mixed rule -/

private def c : Expr := .var "c"

/-- `∫ √c c^x dx = √c c^x / ln c` for `ln c ≠ 0`. -/
def rootTimesExponential : CalculusRule where
  id := "test.rootTimesExponential"
  priority := 0
  description := ""
  provenance := provenanceFromCalculusRulesAndRubi "principal-values-test"
  shape := .antideriv
  x := "x"
  independent := ["c"]
  conditions := [.ne (.app1 .ln c) (.int 0)]
  body := .app2 .mul (.app2 .root c (.int 2)) (.pow c (.var "x"))
  result := .app2 .div (.app2 .mul (.app2 .root c (.int 2)) (.pow c (.var "x"))) (.app1 .ln c)

/-- The usual proof, for every interpretation with the laws. -/
theorem rootTimesExponential_holds_of_laws {I : FieldInterpretation ℂ} {P : PowerExtension I} (L : InterpretationLaws I P) :
    rootTimesExponential.HoldsForIntegrandWithPowers I P rootTimesExponential.body := by
  intro env hc t hF
  have h := hc _ (List.mem_singleton.2 rfl)
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, c, Int.cast_zero] at h
  obtain ⟨⟨-, h1⟩, -, h2⟩ := h
  have hx : ∀ v, Function.update env rootTimesExponential.x v "c" = env "c" := fun v => Function.update_of_ne (by decide) _ _
  refine ⟨hF.mono fun v hv => ⟨hv, ⟨trivial, ?_⟩, ?_⟩, ?_⟩
  · simpa only [evalWithPowers, c, hx] using h1
  · simpa only [evalWithPowers, c, hx] using h2
  have d := ((L.alg.const_base (env "c") t h1).const_mul (I.root (env "c") 2)).div_const (I.ln (env "c"))
  simp only [rootTimesExponential, c, evalWithPowers, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, Int.cast_ofNat]
  refine d.congr_deriv ?_
  field_simp

/-- It holds with principal values, so for `c = -4` too. -/
theorem rootTimesExponential_holds : rootTimesExponential.HoldsWithPrincipalValues .complex :=
  holdsWithPrincipalValues_of_turned (by decide) fun _ h0 h1 =>
    rootTimesExponential_holds_of_laws (InterpretationLaws.turned _ (by linarith [Real.pi_pos]) h1)

/-- `d/dx (2 i (-4)^x / ln(-4)) = 2 i (-4)^x`, with `ln(-4) = ln 4 + i π`. -/
theorem rootTimesExponential_at_neg_four (t : ℂ) :
    HasDerivAt (fun v : ℂ => ComplexFunctions.sqrt (-4) * (-4) ^ v / Complex.log (-4)) (ComplexFunctions.sqrt (-4) * (-4) ^ t) t := by
  have hl : Complex.log (-4) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    rw [Complex.log_im, show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_neg (by norm_num)] at this
    exact Real.pi_ne_zero this
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  have h := rootTimesExponential_holds (fun _ => -4) (fun q hq => by
    obtain rfl := List.mem_singleton.1 hq
    refine ⟨⟨trivial, show (-4 : ℂ) ≠ 0 by norm_num⟩, trivial, ?_⟩
    simp only [evalWithPowers, Int.cast_zero]
    exact hl) t (.of_forall fun v => by
    simp [rootTimesExponential, c, HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      CalculusRule.residualIntegralHoles, PrincipalDomain.complex, h2])
  have h := h.2
  simp only [rootTimesExponential, c, evalWithPowers, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, Int.cast_ofNat] at h
  exact h

/-! ## What does not pass

The logarithm is turned with the powers.  So a logarithm of an argument with `x` passes only if the integrand keeps the argument off
the cut.  The inverse functions are not turned. -/

private def x : Expr := .var "x"

/-- `ln x` for the integrand `√c / x`: nothing keeps `x` off the cut. -/
def logarithmOnItsCut : CalculusRule :=
  { rootTimesExponential with
    conditions := []
    body := .app2 .div (.app2 .root c (.int 2)) x
    result := .app2 .mul (.app2 .root c (.int 2)) (.app1 .ln x) }

theorem not_canBeTurned_logarithmOnItsCut : logarithmOnItsCut.canBeTurned logarithmOnItsCut.body = false := by decide

/-- `√x` in the result for an integrand with a power that may be an integer power. -/
theorem not_canBeTurned_new_root :
    CalculusRule.canBeTurned { rootTimesExponential with body := .pow x (.var "c"), result := .app2 .root x (.int 2) }
      (.pow x (.var "c")) = false := by decide

/-- `arctan` keeps its own cut: it has no value at `2 i`, for constants too. -/
theorem arctan_has_no_value_on_its_cut (δ : ℝ) (E : HeadInterpretation ℂ) (env : String → ℂ) (h : env "c" = 2 * Complex.I) :
    ¬DefinedWithPowers _ (PowerExtension.turned E δ) env (.app1 .arctan c) := fun k => by
  have k : 1 + (env "c") ^ 2 ∈ Complex.slitPlane := k.2
  rw [h, mul_pow, Complex.I_sq] at k
  rcases k with k | k <;> norm_num at k

end OSRTest.PrincipalValuesFromTurnedBranch
