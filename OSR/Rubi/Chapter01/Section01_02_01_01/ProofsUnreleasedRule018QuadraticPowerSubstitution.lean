module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule008AndUnreleasedRules017To018
import OSR.FractionalPower.WithExt
import OSR.Toolkit.GeneralRoot
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.QuadraticRoot
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Rubi.Stated.Common OSR.FractionalPower

/-- The root of a quadratic; the zero of `b + 2 c x` is left out. -/
theorem rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.heads rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.heads, Heads.denominator], fun E hE => ?_⟩
  have D : DenominatorHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) :=
    hE Heads.denominator (by simp [rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.heads]) _ rfl
  have K := PowerDerivativeLaws.realWithHeads E
  have hs : ∀ (env : String → ℝ) (v : ℝ), evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update env "x" v) derivativeOfQuadraticABC = env "b" + 2 * env "c" * v := fun env v => by
    simp [evalWithPowers]
  have hds : ∀ A : String → ℝ, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) A derivativeOfQuadraticABC :=
    fun _ => ⟨trivial, ⟨trivial, trivial⟩, trivial⟩
  have hd : ∀ (env : String → ℝ) (v : ℝ),
      HasStrictDerivAt (fun v => env "b" + 2 * env "c" * v) (2 * env "c") v := fun env v => by
    simpa using ((hasStrictDerivAt_id v).const_mul (2 * env "c")).const_add (env "b")
  have hc₀ : ∀ env : String → ℝ, (∀ c ∈ rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env c) → env "c" ≠ 0 := fun env hc =>
    env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
  change ExcludedPointsAreIsolatedForAllExponents _ _ "x" rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.conditions rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.body [derivativeOfQuadraticABC] ∧
    SubstitutionHoldsForAllExponents _ _ "x" rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.conditions (undefinedAtZerosOf rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.body [derivativeOfQuadraticABC])
      rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.result rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.integrals rubi01_02_01_01UnreleasedRule018QuadraticPowerSubstitution.substs
  constructor
  · intro env hc t _ e he
    obtain rfl := List.mem_singleton.1 he
    refine Filter.Eventually.mono ?_ fun v hv => ⟨hds _, (hs env v).trans_ne hv⟩
    by_cases h : env "b" + 2 * env "c" * t = 0
    · refine eventually_nhdsWithin_of_forall fun v hv h₀ => hv ?_
      exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (hc₀ env hc)) (by linear_combination h₀ - h)
    · exact nhdsWithin_le_nhds ((hd env t).hasDerivAt.continuousAt.eventually_ne h)
  · refine substitutionHoldsForAllExponents_root_of_deriv (e := .var "p") (g := quadraticAPlusBTimesXPlusCTimesXSquared) (x := "x") K
      (Toolkit.PowerAlgebraLaws.real_with_heads E) D (by decide) fun env hc => ?_
    obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2
    replace hq : env "p" = q := hq
    refine ⟨q, fun v => q.den * (|env "b" + 2 * env "c" * v| * (env "b" + 2 * env "c" * v)⁻¹),
      fun v => ⟨trivial, by rw [← hq]; exact Function.update_of_ne (by decide) _ _⟩,
      fun v u hu hF => ?_⟩
    obtain ⟨hF, h₂⟩ := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hF
    have h₀ := (h₂ _ (List.mem_singleton_self _)).2
    rw [hs] at h₀
    have hq' : ∀ w, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" w)
        quadraticAPlusBTimesXPlusCTimesXSquared = env "a" + env "b" * w + env "c" * w ^ 2 := fun w => by
      rw [quadraticAPlusBTimesXPlusCTimesXSquared, evalWithPowers_add, evalWithPowers_add, evalWithPowers_mul, evalWithPowers_mul, evalWithPowers_sq K]
      simp only [evalWithPowers_var, Function.update_self, Function.update_of_ne (show "a" ≠ "x" by decide),
        Function.update_of_ne (show "b" ≠ "x" by decide), Function.update_of_ne (show "c" ≠ "x" by decide)]
    have hp : (PowerExtension.realWithHeads E).powDefined u q := by
      have := hF.2.2.resolve_left (by simp [Expr.closed])
      change (PowerExtension.realWithHeads E).powDefined (evalWithPowers _ _ _ quadraticAPlusBTimesXPlusCTimesXSquared) (Function.update env "x" v "p") at this
      rwa [hu, Function.update_of_ne (by decide), hq] at this
    rw [hq'] at hu
    refine ⟨hasDerivAt_const_mul_sign_zero (hd env v).hasDerivAt.continuousAt h₀ _, fun B hB hx => ?_, hF.1, hp,
      env "b" + 2 * env "c" * v, ?_, h₀, fun y hy hyu hpq _ _ => ?_⟩
    · obtain ⟨d, e⟩ := D.denominator_eval (P := PowerExtension.realWithHeads E) (A := B) (e := .var "p") trivial
        ((hB "p" (by decide) (by decide)).trans hq)
      have hB' : B = Function.update B "x" v := by rw [← hx, Function.update_eq_self]
      have e₁ : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) B derivativeOfQuadraticABC =
          env "b" + 2 * env "c" * v := by
        rw [hB', hs, hB "b" (by decide) (by decide), hB "c" (by decide) (by decide)]
      have e₂ : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) B (.pow derivativeOfQuadraticABC (.int 2)) =
          (env "b" + 2 * env "c" * v) ^ 2 := by rw [evalWithPowers_sq K, e₁]
      refine ⟨⟨⟨d, definedWithPowers_sq _ (hds B), trivial, ⟨((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ 2).2 rfl, ?_⟩⟩,
        definedWithPowers_inv _ (hds B) (e₁.trans_ne h₀)⟩, ?_⟩
      · rw [e₂]
        exact sq_nonneg _
      · rw [evalWithPowers_mul, evalWithPowers_mul, e, evalWithPowers_inv K, e₁, mul_assoc]
        congr 2
        change √(evalWithPowers _ _ _ (.pow derivativeOfQuadraticABC (.int 2))) = _
        rw [e₂, Real.sqrt_sq_eq_abs]
    · simp only [hq']
      have := ((((hasStrictDerivAt_id v).const_mul (env "b")).const_add (env "a")).add
        (((hasStrictDerivAt_id v).pow 2).const_mul (env "c")))
      refine (this.congr_deriv ?_)
      simp
      ring
    · have hk : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
      have hB : ∀ n, n ≠ "x" → Function.update env "x" y n = env n := fun n hn =>
        Function.update_of_ne hn _ _
      obtain ⟨d, e⟩ := D.denominator_eval (P := PowerExtension.realWithHeads E) (A := Function.update env "x" y)
        (e := .var "p") trivial ((hB "p" (by decide)).trans hq)
      obtain ⟨d₁, e₁⟩ := K.evalWithPowers_pow_of_int_exponent (b := .var "x") (u := y) (z := q.den) trivial
        ((evalWithPowers_var _).trans (Function.update_self _ _ _)) hy d (by rw [e]; simp)
      obtain ⟨d₂, e₂⟩ := K.evalWithPowers_pow_of_int_exponent (b := .var "x") (u := y) (z := q.num + q.den - 1)
        (e := .app2 .add (.app2 .mul (denominatorHeadExpression (.var "p")) (.app2 .add (.var "p") (.int 1)))
          (.app2 .mul (.int (-1)) (.int 1))) trivial ((evalWithPowers_var _).trans (Function.update_self _ _ _)) hy
        ⟨⟨d, trivial, trivial⟩, trivial, trivial⟩ (by
          simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var, e, hB "p" (by decide), hq]
          rw [Rat.cast_def]
          push_cast
          field_simp
          ring)
      have e₃ : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" y)
          (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul
            (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 4) (.var "c"))
              (.pow (.var "x") (denominatorHeadExpression (.var "p"))))) = (env "b" + 2 * env "c" * v) ^ 2 := by
        simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var, evalWithPowers_sq K, e₁, zpow_natCast, hyu, ← hu,
          hB "a" (by decide), hB "b" (by decide), hB "c" (by decide)]
        push_cast
        ring
      have e₄ : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" y)
          (.app2 .root (.app2 .add (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
            (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.app2 .mul (.app2 .mul (.int 4)
              (.var "c")) (.pow (.var "x") (denominatorHeadExpression (.var "p"))))) (.int 2)) =
          |env "b" + 2 * env "c" * v| := by
        rw [← Real.sqrt_sq_eq_abs, ← e₃]
        rfl
      refine ⟨⟨d₂, definedWithPowers_inv _ ⟨⟨⟨definedWithPowers_sq _ trivial, ⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩,
        ⟨trivial, trivial⟩, d₁⟩, trivial, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ 2).2 rfl, ?_⟩
        (e₄.trans_ne (abs_ne_zero.2 h₀))⟩, ?_⟩
      · rw [e₃]
        exact sq_nonneg _
      · rw [evalWithPowers_excludedExpressionsNonzero]
        change (PowerExtension.realWithHeads E).pow (evalWithPowers _ _ _ quadraticAPlusBTimesXPlusCTimesXSquared) (Function.update env "x" v "p") = _
        rw [hq', hu, Function.update_of_ne (by decide), hq, hpq]
        change _ = _ * (evalWithPowers _ _ _ (.app2 .mul _ (.pow _ (.int (-1)))) * _)
        erw [evalWithPowers_mul, e₂, evalWithPowers_inv K, e₄]
        beta_reduce
        have := abs_ne_zero.2 h₀
        rw [← hyu, zpow_sub_one₀ hy, zpow_add₀ hy, zpow_natCast]
        have := pow_ne_zero q.den hy
        generalize |env "b" + 2 * env "c" * v| = Z at *
        generalize env "b" + 2 * env "c" * v = W at *
        generalize y ^ q.den = U at *
        generalize y ^ q.num = V at *
        field_simp

end

end OSR.Rubi
