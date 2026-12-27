module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules003To046
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EvenPower
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: rules that RUBI chooses by a sign it cannot always decide -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.heads rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.heads rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule003PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.heads rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.heads rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule004PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.conditions rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.body rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.result rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  have hk : ∃ k : ℤ, env "p" = k := by tauto
  have hm : P.powDefined (I.ext.fn "u" [x]) (env "m") := by tauto
  have hn : P.powDefined (I.ext.fn "u" [x]) (env "n") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_mul_pow_neg hn
  have hv : P.powDefined (env "a" * P.pow (I.ext.fn "u" [x]) (env "n") + I.ext.fn "v" [x]) (env "p") := by tauto
  obtain ⟨f1, f2, f3⟩ := L.pow_mul_exponent_mul_pow_of_int (w := env "a" + P.pow (I.ext.fn "u" [x]) (-1 * env "n") * I.ext.fn "v" [x]) hk hn hv
    (by linear_combination -(I.ext.fn "v" [x]) * e1)
  rw [mul_comm (env "p") (env "n")] at f1 f3
  obtain ⟨g1, g2⟩ := L.alg.add _ _ _ hm f1
  refine ⟨by tauto, ?_⟩
  rw [g2]
  linear_combination (P.pow (I.ext.fn "u" [x]) (env "m") * I.ext.fn "w" [x]) * f3

theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.heads rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.heads], fun E _ =>
    rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.heads rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting.heads], fun E _ =>
    rubi09_03Rule012FunctionPowerTimesPowerOfPowerSumInFunctionTimesFunctionRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : PolynomialLawsNearPoint I P) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.body)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.body)
    (hW : ∀ env (x : 𝕜), AllConditionsHold I P env rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.conditions → DefinedWithPowers I P (Function.update env "x" x) F →
      P.powDefined x (env "r") → P.powDefined x (env "s") →
        P.powDefined (P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r"))) (env "m") → P.powDefined (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) (env "m")) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.conditions F rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.result rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, by decide⟩ fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  clear hN
  have hw := hW env x hc ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF))
  simp only [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  obtain ⟨hK0, -, -, -, c5⟩ := hc
  have hr : P.powDefined x (env "r") := by clear c5; tauto
  have hs : P.powDefined x (env "s") := by clear c5; tauto
  have hv : P.powDefined (env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s")) (env "m") := by clear c5; tauto
  have hK : ∃ k : ℤ, I.ext.fn "k" [env "m"] = k := by clear c5; tauto
  have hK' : I.ext.fnDefined "k" [env "m"] := by clear c5; tauto
  obtain ⟨d1, e1⟩ := L.pow_eq_pow_mul_pow_sub hr hs
  have e2 : env "a" * P.pow x (env "r") + env "b" * P.pow x (env "s") = P.pow x (env "r") * (env "a" + env "b" * P.pow x (env "s" + -1 * env "r")) := by rw [e1]; ring
  replace hw := hw hr hs (e2 ▸ hv)
  have hx := L.pow.ne_zero _ _ hr
  have h1 : P.powDefined x (env "m" * env "r") := by
    by_cases hm : ∃ k : ℤ, env "m" = k
    · exact (L.pow_mul_exponent_mul_pow_of_int hm hr hv e2).1
    by_cases h2 : ∃ k : ℤ, env "r" = k
    · by_cases h3 : ∃ k : ℤ, env "s" = k
      · obtain ⟨k, h4⟩ : ∃ k : ℤ, env "r" * env "m" = k := by
          rcases c5 with (h | h | h) | h
          exacts [(hm h).elim, (h h2).elim, (h h3).elim, h]
        rw [mul_comm, h4]
        exact L.pow.int_defined _ _ hx
      · exact L.pow_of_nonint _ _ _ h3 hs
    · exact L.pow_of_nonint _ _ _ h2 hr
  clear c5
  obtain ⟨k, hk⟩ := hK
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := L.hasDerivAt_sum_of_powers_ratio_eq_zero hr hs h1 hw hv hk
  exact ⟨by tauto, by tauto, g5, by linear_combination I.ext.fn "u" [x] * g6⟩

theorem rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.heads rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.heads], fun E _ =>
    rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws (.realWithHeads E) (fun _ h => h) (fun _ => rfl) fun env x hc _ hr hs hv => by
      have h3 : ((∃ k : ℤ, env "m" = k) ∨ (¬∃ k : ℤ, env "r" = k) ∨ ¬∃ k : ℤ, env "s" = k) ∨
          ∃ k : ℤ, env "r" * 2⁻¹ = k := by
        simp only [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, exprValue, TermIsDefined, Expr.closed, zpow_neg, zpow_ofNat, pow_one,
          Int.reduceNeg, Int.reduceLT, forall_const, ne_eq, OfNat.ofNat_ne_zero, Int.cast_ofNat,
          not_false_eq_true, and_true, true_and] at hc
        tauto
      by_cases hm : ∃ k : ℤ, env "m" = k
      · exact .inr ⟨right_ne_zero_of_mul (hv.elim ne_of_gt (·.1)), hm⟩
      have p : ∀ {y e : ℝ}, (PowerExtension.realWithHeads E).powDefined y e → (¬∃ k : ℤ, e = k) → 0 < y :=
        fun h h' => h.elim id fun h => (h' h.2).elim
      have h0 : 0 < x ^ env "r" := rpow_pos_of_even (hr.elim ne_of_gt (·.1)) (by
        rcases h3 with (h | h | h) | h
        exacts [(hm h).elim, .inl (p hr h), .inl (p hs h), .inr h])
      exact .inl ((mul_pos_iff_of_pos_left h0).1 (p hv hm))⟩

theorem rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.heads rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting.heads], fun E _ => ⟨by
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t ht e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have L := PolynomialLawsNearPoint.complexWithHeads E
    have hb : env "b" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting])
    have hsr : env "s" + -1 * env "r" ≠ 0 := by
      have h := hc (.ne (.var "s") (.var "r")) (by simp [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, true_and] at h
      exact fun h1 => h (by linear_combination h1)
    have hq : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "s" + -1 * env "r") :=
      ht.mono fun v hv => by
        simp only [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self, Expr.closed, ite_true, ite_false, true_and, and_true,
          Bool.false_and, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or] at hv
        exact (L.pow_eq_pow_mul_pow_sub (r := env "r") (s := env "s") hv.2.1.1 hv.2.1.2).1
    refine ⟨hq.mono fun v hv => ?_,
      ((((HasNonzeroDerivativeNear.var t).pow hsr hq).const_mul hb).const_add (env "a")).congr fun v => ?_⟩
    · simpa [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, Expr.closed] using hv
    · simp only [rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting, evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Int.cast_neg, Int.cast_one]
      rfl,
    rubi09_03Rule046FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws (.complexWithHeads E) (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1)
      (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _) fun env x hc hF _ _ _ => by
        have h := (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
          Function.update_self, Int.reduceNeg, Int.cast_neg, Int.cast_one] at h
        exact .inl h⟩⟩

end

end OSR.Rubi
