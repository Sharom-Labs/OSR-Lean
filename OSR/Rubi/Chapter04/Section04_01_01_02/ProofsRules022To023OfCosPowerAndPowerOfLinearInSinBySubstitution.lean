module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.StatedRules001To038
public import OSR.SymbolicDerivative.Laws
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase.conditions rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase.body rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have ep := hcs (.eq (.var "p") (.int 1)) (by simp [rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase])
  have hd := hcs (.ne Toolkit.bTimesFTimesMPlusOne (.int 0)) (by simp [rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase])
  norm_num [Condition.Holds, Defined, eval, Toolkit.bTimesFTimesMPlusOne, Toolkit.exponentPlusOne] at ep hd
  have one : I.toInt? (1 : 𝕜) = some 1 := (I.toInt?_eq _ _).mpr (by simp)
  have two : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq _ _).mpr (by simp)
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase, Toolkit.powerPOfGTimesCosine, Defined, eval, hm] at h
  norm_num [rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase, Toolkit.powerPOfGTimesCosine, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Defined, eval, ep, one, hm] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase, Toolkit.powerPOfGTimesCosine, Toolkit.linearInSineOfEPlusFTimesX, Toolkit.linearEPlusFTimesX, Toolkit.linearExpression, Toolkit.bTimesFTimesMPlusOne, Toolkit.exponentPlusOne,
    IsDifferentiable, derivativeExpr, Defined, eval, Expr.varList, ep, one, two, hm, Toolkit.toInt_add_one hm]
  all_goals try solve | grind -ring
  obtain ⟨⟨hb, hf⟩, hm1⟩ := hd
  field_simp

theorem rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase_holds_real_integer_exponents : rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase.Holds .real :=
  rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase_holds_complex_integer_exponents : rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase.Holds .complex :=
  rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase_holds_of_laws_integer_exponents DerivativeLaws.complex


/-- The primitive for one cosine uses the ordinary power rule, without a balance or integer test. -/
def rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders : CalculusRule :=
  { rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase with
    id := "integration.rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.2 (g cos)^p (a+b sin)^m:22"
    conditions := [.eq (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)] }

open OSR.FractionalPower OSR.Toolkit in
private theorem rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders_holds_of_laws [CharZero 𝕜] {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders.conditions rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders.body rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders.result := by
  intro env hc t hF
  simp [rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders, rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCase, powerPOfGTimesCosine, linearInSineOfEPlusFTimesX,
    linearEPlusFTimesX, linearExpression, bTimesFTimesMPlusOne, exponentPlusOne,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  obtain ⟨hp, ⟨hb, hf⟩, hm⟩ := hc
  rw [hp]
  have hd := hF.2.mono fun _ h => L.pow.defined_add_one h
  have hu := hasDerivAt_fieldInterpretation_sin_linear ⟨L.fn.sin, L.fn.cos, L.fn.sq⟩ (env "e") (env "f") t
  have ha := L.pow.hasDerivAt_comp_div (f := fun v => env "a" + env "b" * I.sin (env "e" + env "f" * v)) hd.self_of_nhds ((hu.const_mul (env "b")).const_add (env "a"))
  refine ⟨⟨hd, ⟨hb, hf⟩, hm⟩, (((ha.const_mul (env "g")).div_const _)).congr_deriv ?_⟩
  have h0 := L.pow.ne_zero _ _ hF.2.self_of_nhds
  rw [L.pow.pow_one, L.pow.pow_add_one _ h0]
  field_simp

open OSR.FractionalPower OSR.Toolkit in
theorem rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders_holds_real :
    rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders_holds_of_laws InterpretationLaws.real

open OSR.FractionalPower OSR.Toolkit in
theorem rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders_holds_complex :
    rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders.HoldsForAllExponents .complex := .of_off_all_cuts (by decide)
  (rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitutionExponentOneCaseForAllOrders_holds_of_laws InterpretationLaws.complex)

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitution .real :=
  real_trig_substitution_holds_near (a := "e") (b := "f") .cos (by decide) fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 3)
      rfl))
    have hg₀ : env "g" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "g") (H₀ _ (List.mem_of_getElem? (i := 2)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 5)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 0)
        rfl))
    have hm : ¬ ∃ k : ℤ, env "m" = k := RealRule.not_exists_int_of_nint_condition (H₀ _ (List.mem_of_getElem? (i := 1) rfl))
    refine ⟨fun σ => env "a" ^ 2 * (env "g" * σ) ^ (env "p" + 1) * (env "f" * env "g" * (env "a" ^
      env "p" * env "a"))⁻¹, fun v => Real.sin (env "e" + env "f" * v), fun v hF => ?_⟩
    dsimp only [rubi04_01_01_02Rule023CosPowerTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hc : Real.cos (env "e" + env "f" * v) ≠ 0 := right_ne_zero_of_mul (hF.1.elim (fun h =>
      h.ne') fun h => h.1)
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.pos_of_not_int hm
      hF.2
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅, q₆, q₇, q₈⟩ := RealRule.rpow_mul_of_eq_sign_mul_abs hg₀ hc s₁ s₃ hF.1
    have p₁ : |env "a" * Real.cos (env "e" + env "f" * v)| ^ env "p" = env "a" ^ env "p" * |Real.cos
      (env "e" + env "f" * v)| ^ env "p" := by
      rw [x₄, Real.mul_rpow ha.le (abs_nonneg _)]
    have p₂ := (Real.rpow_pos_of_pos ha (env "p")).ne'
    rw [s₀]
    refine ⟨hc, fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide), hE "g" (by decide) (by decide), hE "p" (by decide)
      (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [q₁, q₃, mul_assoc (env "f" * env "g"), RealRule.rpow_half_add_one x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      field_simp
    · rw [q₀, q₃, RealRule.rpow_add_half_mul_rpow_half_eq_abs x₁ x₂ hac x₃, p₁, x₄]
      generalize (env "g" * σ) ^ env "p" = G at *
      generalize |Real.cos (env "e" + env "f" * v)| ^ env "p" = K at *
      generalize env "a" ^ env "p" = Q at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination -M * s₂

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A power of a product with a positive factor, where the power is defined. -/
theorem Section04_01_01_02.rpow_mul_pos {X y p : ℝ} (hy : 0 < y) (h : 0 < X * y ∨ ∃ k : ℤ, p = k) :
    (X * y) ^ p = X ^ p * y ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · exact Real.mul_rpow (pos_of_mul_pos_left h hy.le).le hy.le
  · simp only [Real.rpow_intCast, mul_zpow]

/-- `(1 + s) ^ (q/2) (1 - s) ^ (q/2) = |c| ^ q` if `s ^ 2 + c ^ 2 = 1` and `c ≠ 0`. -/
theorem Section04_01_01_02.one_add_sub_half_rpow_mul_eq_abs_rpow {s c q : ℝ} (h1 : 0 < 1 + s) (h2 : 0 < 1 + -s) (h : s ^ 2 + c ^ 2 = 1) :
    (1 + s) ^ (q * 2⁻¹) * (1 + -s) ^ (q * 2⁻¹) = |c| ^ q := by
  rw [← Real.mul_rpow h1.le h2.le, show (1 + s) * (1 + -s) = |c| ^ (2 : ℝ) by
    rw [Real.rpow_two, sq_abs]; linear_combination -h, ← Real.rpow_mul (abs_nonneg c)]
  congr 1
  ring

/-- RUBI 4.1.1.2 #22 over ℝ: `(g cos u) ^ (p + 1)/((1 - sin u) (1 + sin u)) ^ ((p + 1)/2)` is
locally constant. -/
theorem rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitution_holds_real : rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitution.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule022CosPowerTimesPowerOfLinearInSinSubstitution, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m,
    env "p" = p at *
  obtain ⟨⟨-, hab⟩, ⟨n, hn⟩, hg, hf, -, ha, hb, -⟩ := hcs
  obtain ⟨hP, -⟩ := hF
  have hmn : m = n := (intValue?_eq_some_iff _ _).1 hn
  simp only [Real.rpow_neg_one]
  obtain ⟨k, hk⟩ : ∃ k, k = b * a⁻¹ := ⟨_, rfl⟩
  have hbk : b = a * k := by rw [hk]; field_simp
  have hk1 : k = 1 ∨ k = -1 := by
    have h : b ^ 2 = a ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h with h | h
    · exact Or.inl (by rw [hk, h, mul_inv_cancel₀ ha])
    · exact Or.inr (by rw [hk, h, neg_mul, mul_inv_cancel₀ ha])
  rw [← hk]
  have hc : ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) ≠ 0 :=
    hP.mono fun v h => h.elim (fun h => right_ne_zero_of_mul h.ne') fun h => h.1.2
  have hs : ∀ v, Real.cos (e + f * v) ≠ 0 →
      0 < 1 + Real.sin (e + f * v) ∧ 0 < 1 + -Real.sin (e + f * v) := fun v h => by
    have h1 := Real.sin_sq_add_cos_sq (e + f * v)
    have h2 := pow_pos (abs_pos.2 h) 2
    rw [sq_abs] at h2
    have h3 := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith :
      Real.sin (e + f * v) ^ 2 < 1))
    constructor <;> linarith [h3.1, h3.2]
  have hks : 0 < 1 + k * Real.sin (e + f * t) ∧ 0 < 1 + -(k * Real.sin (e + f * t)) := by
    have := hs t hc.self_of_nhds
    rcases hk1 with h | h <;> rw [h] <;> constructor <;> linarith [this.1, this.2]
  have hq : ∀ v, 0 < g * Real.cos (e + f * v) ∨
      (¬g = 0 ∧ ¬Real.cos (e + f * v) = 0) ∧ (∃ k : ℤ, p = k) →
      0 < g * Real.cos (e + f * v) ∨ ∃ k : ℤ, p + 1 = k := fun v h =>
    h.imp_right fun ⟨_, k, hk⟩ => ⟨k + 1, by rw [hk]; push_cast; ring⟩
  obtain ⟨σ, hσ, hσv⟩ : ∃ σ : ℝ, σ * σ = 1 ∧
      ∀ᶠ v in 𝓝 t, Real.cos (e + f * v) = σ * |Real.cos (e + f * v)| := by
    have hcont : ContinuousAt (fun v => Real.cos (e + f * v)) t := by fun_prop
    rcases lt_or_gt_of_ne hc.self_of_nhds with h | h
    · exact ⟨-1, by norm_num, (hcont.eventually_lt_const h).mono fun v h => by
        rw [abs_of_neg h]; ring⟩
    · exact ⟨1, by norm_num, (hcont.eventually_const_lt h).mono fun v h => by
        rw [abs_of_pos h]; ring⟩
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ ▸ one_ne_zero)
  have hpow : ∀ v, Real.cos (e + f * v) = σ * |Real.cos (e + f * v)| →
      Real.cos (e + f * v) ≠ 0 → ∀ q : ℝ, (0 < g * Real.cos (e + f * v) ∨ ∃ k : ℤ, q = k) →
      (g * Real.cos (e + f * v)) ^ q = (g * σ) ^ q * |Real.cos (e + f * v)| ^ q :=
    fun v h h0 q hq => by
      have e1 : g * Real.cos (e + f * v) = g * σ * |Real.cos (e + f * v)| := by
        rw [mul_assoc, ← h]
      rw [e1] at hq ⊢
      exact Section04_01_01_02.rpow_mul_pos (abs_pos.2 h0) hq
  refine ⟨⟨⟨Or.inr (Or.inr ⟨ha, -1, by simp⟩), ?_⟩, Or.inr (Or.inr ⟨ha, -1, by simp⟩), ?_⟩,
    fun Φ hΦ => ⟨⟨⟨Or.inr ⟨ha, n, hmn⟩, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
  · exact ((by fun_prop : ContinuousAt (fun x => 1 + k * x) _).eventually_const_lt hks.1).mono
      fun _ => Or.inl
  · exact ((by fun_prop : ContinuousAt (fun x => k * x) _).eventually_lt_const
      (by linarith [hks.2])).mono fun _ => Or.inl
  · filter_upwards [hP, hc] with v h h0
    exact (hq v h).imp_right fun h => ⟨⟨hg, h0⟩, h⟩
  · exact hc.mono fun v h => Or.inl (hs v h).1
  · exact hc.mono fun v h => Or.inl (by linarith [(hs v h).2])
  · refine hc.mono fun v h => Or.inr (Or.inr ⟨⟨⟨⟨hf, hg⟩, ?_⟩, ?_⟩, -1, by simp⟩)
    · exact (Real.rpow_pos_of_pos (hs v h).1 _).ne'
    · exact (Real.rpow_pos_of_pos (hs v h).2 _).ne'
  have hK : ∀ᶠ v in 𝓝 t, a ^ m * (g * Real.cos (e + f * v)) ^ (p + 1) *
      (f * g * (1 + Real.sin (e + f * v)) ^ ((p + 1) * 2⁻¹) *
        (1 + -Real.sin (e + f * v)) ^ ((p + 1) * 2⁻¹))⁻¹ =
      a ^ m * (g * σ) ^ (p + 1) * (f * g)⁻¹ := by
    filter_upwards [hP, hc, hσv] with v h h0 h1
    rw [hpow v h1 h0 _ (hq v h), mul_assoc (f * g),
      Section04_01_01_02.one_add_sub_half_rpow_mul_eq_abs_rpow (hs v h0).1 (hs v h0).2 (Real.sin_sq_add_cos_sq _)]
    have := (Real.rpow_pos_of_pos (abs_pos.2 h0) (p + 1)).ne'
    field_simp
  have hu : HasDerivAt (fun v => Real.sin (e + f * v)) (Real.cos (e + f * t) * f) t := by
    have h : HasDerivAt (fun v => e + f * v) f t := by
      simpa using ((hasDerivAt_id t).const_mul f).const_add e
    exact h.sin
  refine (((hΦ.comp t hu).const_mul _).congr_of_eventuallyEq
    (hK.mono fun v h => congrArg (· * Φ "I1" (Real.sin (e + f * v))) h)).congr_deriv ?_
  have h0 := hc.self_of_nhds
  have h1 := hσv.self_of_nhds
  have h2 := hP.self_of_nhds
  have e1 := hpow t h1 h0 p (h2.imp_right fun h => h.2)
  have hy := abs_pos.2 h0
  have e2 : |Real.cos (e + f * t)| ^ p =
      |Real.cos (e + f * t)| ^ (p + -1) * |Real.cos (e + f * t)| := by
    rw [← Real.rpow_add_one hy.ne']; congr 1; ring
  have e3 : (1 + k * Real.sin (e + f * t)) ^ ((p + -1) * 2⁻¹) *
      (1 + -(k * Real.sin (e + f * t))) ^ ((p + -1) * 2⁻¹) = |Real.cos (e + f * t)| ^ (p + -1) :=
    Section04_01_01_02.one_add_sub_half_rpow_mul_eq_abs_rpow hks.1 hks.2 (by
      have := Real.sin_sq_add_cos_sq (e + f * t)
      rcases hk1 with h | h <;> rw [h] <;> linear_combination this)
  have e4 : (a + b * Real.sin (e + f * t)) ^ m =
      a ^ m * (1 + k * Real.sin (e + f * t)) ^ m := by
    rw [hbk, show a + a * k * Real.sin (e + f * t) = a * (1 + k * Real.sin (e + f * t)) by ring]
    exact Section04_01_01_02.rpow_mul_pos hks.1 (Or.inr ⟨n, hmn⟩)
  rw [Real.rpow_add hks.1, mul_assoc ((1 + k * Real.sin (e + f * t)) ^ m), e3, e1, e2, e4,
    Real.rpow_add_one (mul_ne_zero hg hσ0)]
  generalize |Real.cos (e + f * t)| ^ (p + -1) = Y, (g * σ) ^ p = W, a ^ m = A,
    (1 + k * Real.sin (e + f * t)) ^ m = U
  generalize |Real.cos (e + f * t)| = y at h1
  rw [h1]
  field_simp
  linear_combination (A * W * U * Y * y) * hσ

end

end OSR.Rubi
