module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRule004
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EvenPower
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.VariesQuadratic

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.2: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.body)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.body)
    (hW : ∀ env (x : 𝕜), AllConditionsHold I P env rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.conditions → DefinedWithPowers I P (Function.update env "x" x) F →
      P.powDefined x (env "m") → P.powDefined x (env "q") → P.powDefined x (env "n") →
        I.rootDefined (P.pow x (env "q") * (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q")))) 2 →
          I.root (P.pow x (env "q") * (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q")))) 2 ≠ 0 →
            I.rootDefined (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q"))) 2 ∧ env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q")) ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.conditions F rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.result rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.integrals := by
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, by decide⟩ fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  clear hN
  have hw := hW env x hc ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF))
  simp only [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hr : env "r" = 2 * env "n" + -1 * env "q" := by tauto
  rw [hr] at hF ⊢
  have hm : P.powDefined x (env "m") := by tauto
  have hq : P.powDefined x (env "q") := by tauto
  have hn : P.powDefined x (env "n") := by tauto
  have hx := L.pow.ne_zero _ _ hq
  have key : ∀ y, P.powDefined y (env "q") → P.powDefined y (env "n") →
      P.powDefined y (env "n" + -1 * env "q") ∧ P.powDefined y (2 * (env "n" + -1 * env "q")) ∧
        P.powDefined y (2 * env "n" + -1 * env "q") ∧
          env "a" * P.pow y (env "q") + env "b" * P.pow y (env "n") + env "c" * P.pow y (2 * env "n" + -1 * env "q") = P.pow y (env "q") * (env "a" + env "b" * P.pow y (env "n" + -1 * env "q") + env "c" * P.pow y (2 * (env "n" + -1 * env "q"))) := fun y hq hn => by
    obtain ⟨d1, e1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 1 0 (env "n" + -1 * env "q") hq hn (by push_cast; ring)
    obtain ⟨d2, e2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-2) 2 0 (2 * (env "n" + -1 * env "q")) hq hn (by push_cast; ring)
    obtain ⟨d3, e3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 2 0 (2 * env "n" + -1 * env "q") hq hn (by push_cast; ring)
    have q0 := L.alg.ne_zero _ _ hq
    refine ⟨d1, d2, d3, ?_⟩
    rw [e1, e2, e3]
    simp only [zpow_neg, zpow_one, zpow_zero, mul_one, zpow_ofNat]
    field_simp
  obtain ⟨d1, d2, d3, e⟩ := key x hq hn
  have hR : I.rootDefined (env "a" * P.pow x (env "q") + env "b" * P.pow x (env "n") + env "c" * P.pow x (2 * env "n" + -1 * env "q")) 2 ∧ I.root (env "a" * P.pow x (env "q") + env "b" * P.pow x (env "n") + env "c" * P.pow x (2 * env "n" + -1 * env "q")) 2 ≠ 0 := by tauto
  obtain ⟨w1, w2⟩ := hw hm hq hn (e ▸ hR.1) (e ▸ hR.2)
  have w3 : I.root (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q"))) 2 ≠ 0 := fun h => w2 (by rw [← L.root_sq _ w1, h]; simp)
  have h1 : P.powDefined x (env "q" * 2⁻¹) := by
    by_cases h2 : ∃ k : ℤ, env "q" = k
    · by_cases h3 : ∃ k : ℤ, env "m" = k
      · by_cases h4 : ∃ k : ℤ, env "n" = k
        · obtain ⟨k, h5⟩ : ∃ k : ℤ, env "q" * 2⁻¹ = k := by tauto
          rw [h5]
          exact L.pow.int_defined _ _ hx
        · exact L.pow_of_nonint _ _ _ h4 hn
      · exact L.pow_of_nonint _ _ _ h3 hm
    · exact L.pow_of_nonint _ _ _ h2 hq
  obtain ⟨d4, e4⟩ := L.pow_eq_pow_mul_pow_sub h1 hm
  have h5 : env "m" + -1 * env "q" * 2⁻¹ = env "m" + -1 * (env "q" * 2⁻¹) := by ring
  rw [h5]
  refine ⟨by tauto, by tauto, ?_, ?_⟩
  · have X := HasLogarithmicDerivativeAsLeftFactorAt.id hx
    have W := HasLogarithmicDerivativeAsLeftFactorAt.of_hasDerivAt
      (f := fun v => env "a" + env "b" * P.pow v (env "n" + -1 * env "q") +
        env "c" * P.pow v (2 * (env "n" + -1 * env "q"))) w2 ((((L.pow.deriv _ _ d1).const_mul (env "b")).const_add
      (env "a")).fun_add ((L.pow.deriv _ _ d2).const_mul (env "c")))
    have V := ((X.pow L.pow hq (L.alg.ne_zero _ _ hq)).mul W).congr
      (((L.pow.defined_nhds _ _ hq).and (L.pow.defined_nhds _ _ hn)).mono fun v hv =>
        (key v hv.1 hv.2).2.2.2)
    refine (((X.pow L.pow h1 (L.alg.ne_zero _ _ h1)).mul (W.root L.toInterpretationLaws w1)).mul
      (V.root L.toInterpretationLaws hR.1).inv).deriv.congr_deriv ?_
    ring
  · rw [e4]
    generalize I.root (env "a" + env "b" * P.pow x (env "n" + -1 * env "q") + env "c" * P.pow x (2 * (env "n" + -1 * env "q"))) 2 = S at w3 ⊢
    field_simp

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.heads rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.heads], fun E _ =>
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting_holds_of_laws (.realWithHeads E) (fun _ h => h) (fun _ => rfl) fun env x hc _ hm hq hn h1 h2 => by
      have h0 : 0 < x ^ env "q" := rpow_pos_of_even (hq.elim ne_of_gt (·.1)) (by
        have p : ∀ {e : ℝ}, (PowerExtension.realWithHeads E).powDefined x e → (¬∃ k : ℤ, e = k) → 0 < x :=
          fun h h' => h.elim id fun h => (h' h.2).elim
        have h3 : ((∃ k : ℤ, env "q" * 2⁻¹ = k) ∨ ¬∃ k : ℤ, env "q" = k) ∨
            (¬∃ k : ℤ, env "m" = k) ∨ ¬∃ k : ℤ, env "n" = k := by
          simpa [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, exprValue, TermIsDefined] using hc.2.2.2.1
        rcases h3 with (h | h) | h | h
        exacts [.inr h, .inl (p hq h), .inl (p hm h), .inl (p hn h)])
      have h3 := (mul_nonneg_iff_of_pos_left h0).1 h1.2
      exact ⟨⟨h1.1, h3⟩, fun h => h2 (by rw [h, mul_zero]; exact Real.sqrt_zero)⟩⟩

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.heads rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.heads], fun E _ => ⟨by
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t ht e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have L := PolynomialLawsNearPoint.complexWithHeads E
    have hb : env "b" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting])
    have hnq : env "n" + -1 * env "q" ≠ 0 := by
      have h := hc (.ne (.var "n") (.var "q")) (by simp [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, true_and] at h
      exact fun h1 => h (by linear_combination h1)
    have hq : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n" + -1 * env "q") :=
      ht.mono fun v hv => by
        simp only [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, Expr.closed, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or] at hv
        exact (L.pow_eq_pow_mul_pow_sub (r := env "q") (s := env "n") hv.2.1.1.1.1 hv.2.1.1.1.2).1
    have hy := (HasNonzeroDerivativeNear.var t).pow hnq hq
    have hs : ∀ v : ℂ, v ^ (2 * (env "n" + -1 * env "q")) = (v ^ (env "n" + -1 * env "q")) ^ 2 :=
      fun v => by exact_mod_cast Complex.cpow_nat_mul v 2 (env "n" + -1 * env "q")
    refine ⟨hq.mono fun v hv => ?_, ((hasNonzeroDerivativeNear_quadratic (c := env "c") hy (hq.mono fun v hv =>
      (PowerDerivativeLaws.complex.deriv _ _ hv).differentiableAt) (.inl hb)).const_add (env "a")).congr fun v => ?_⟩
    · have h2 := (L.alg.mul_int _ _ 2 hv).1
      rw [mul_comm] at h2
      simp only [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Expr.closed, Bool.false_and, Bool.and_false, Bool.false_eq_true, false_and, false_or, true_and, and_true,
        Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h2 ⊢
      exact ⟨hv, h2⟩
    · simp only [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Int.cast_neg, Int.cast_one, Int.cast_ofNat]
      change env "a" + env "b" * v ^ (env "n" + -1 * env "q") +
        env "c" * v ^ (2 * (env "n" + -1 * env "q")) = _
      rw [hs]
      ring,
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting_holds_of_laws (.complexWithHeads E) (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1)
      (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _) fun env x hc hF _ _ _ h1 _ => by
        have h := (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
          Function.update_self, Int.reduceNeg, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at h
        exact ⟨⟨h1.1, .inl h⟩, Complex.slitPlane_ne_zero h⟩⟩⟩

end

end OSR.Rubi
