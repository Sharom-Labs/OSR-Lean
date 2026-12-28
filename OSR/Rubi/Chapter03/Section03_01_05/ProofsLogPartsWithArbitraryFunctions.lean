module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules029To060AndUnreleasedRules058To059
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SharedIntegrals

/-! # Parts with an arbitrary first residual integrand -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Both user functions are defined in this witness; both affine scales can vanish. -/
def sharedLogFunctionSample {K : Type} [Zero K] [One K] : HeadInterpretation K :=
  { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

/-- A negative fractional power of the user function. -/
def sharedLogParameterSample {K : Type} [Field K] (s : String) : K :=
  if s = "m" then -(1/2) else if s = "d" ∨ s = "f" then 0 else 1

/-- No assumption on the unrelated factor: only its definedness is used. -/
def rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors : CalculusRule :=
  { rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:59"
    offCutComplex := []
    conditions := [] }

def rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.heads : List HeadSemantics := []

/-- The same parts formula on a moving-logarithm chart. -/
def rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm : CalculusRule :=
  { rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:59"
    conditions := [.ne (.var "n") (.int 0)] }

def rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.heads : List HeadSemantics := []

private theorem shared_log_function0_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (cs : List Condition) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.body rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.result rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp; ring1)

theorem rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors_holds_real : rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.HoldsForAllExponentsWithHeads rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.heads],
    fun E _ => shared_log_function0_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) _⟩

theorem rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm_holds_complex : rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.HoldsForAllExponentsWithHeads rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.heads])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hc t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hn := ne_zero_of_conditionHoldsWithPowers hc "n" (by simp [rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm])
      have hC : env "c" ≠ 0 := by
        have h := hF (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (by decide)
        intro h0
        simpa [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
          FieldInterpretation.complex, h0] using h.self_of_nhds
      exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hC hn (hF _ (by decide)))
    fun E _ => shared_log_function0_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) _

theorem rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors_instance :
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers
      (FieldInterpretation.real.withHeadInterpretation (sharedLogFunctionSample : HeadInterpretation ℝ))
      (PowerExtension.realWithHeads sharedLogFunctionSample) (Function.update sharedLogParameterSample "x" x) rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.body := by
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
  change 0 < x at hx
  norm_num [rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors, rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts, sharedLogParameterSample, sharedLogFunctionSample, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Real.rpow_one, hx, ne_of_gt hx]

theorem rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm_instance :
    (∀ c ∈ rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.conditions, ConditionHoldsWithPrincipalValues
      (FieldInterpretation.complex.withHeadInterpretation sharedLogFunctionSample)
      (PowerExtension.complexWithHeads sharedLogFunctionSample) .complex sharedLogParameterSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation sharedLogFunctionSample)
      (PowerExtension.complexWithHeads sharedLogFunctionSample) .complex rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.varyingVariables
      (Function.update sharedLogParameterSample "x" x) rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have : c = .ne (.var "n") (.int 0) := List.mem_singleton.1 hc
    subst c
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedLogParameterSample]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (1 : ℂ) ∈ Complex.slitPlane by simp)] with x hx
    norm_num [rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm, rubi03_01_05Rule059PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts, sharedLogParameterSample, sharedLogFunctionSample, HasValueOffCuts,
      ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, evalArgumentsWithPowers, PrincipalDomain.complex,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_one, hx, Complex.slitPlane_ne_zero hx]

/-- No assumption on the unrelated factor: only its definedness is used. -/
def rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors : CalculusRule :=
  { rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:58"
    offCutComplex := []
    conditions := [] }

def rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.heads : List HeadSemantics := []

/-- The same parts formula on a moving-logarithm chart. -/
def rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm : CalculusRule :=
  { rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm"
    legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:58"
    conditions := [.ne (.var "n") (.int 0)] }

def rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.heads : List HeadSemantics := []

private theorem shared_log_function1_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) (cs : List Condition) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.body rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.result
        rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2
      .mul (.var "c") (.pow (.var "x") (.var "n")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c")
          (.pow (.var "x") (.var "n"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env hb x hF hN y z hz => ?_
  simp only [rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, one_mul, IsDifferentiableTerm, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_true] at hF hN hz ⊢
  have l0 : I.lnDefined (env "c" * P.pow x (env "n")) := by tauto
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.ln lc l0 rfl
  have n0 := lc.ln_ne _ l0
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : P.powDefined x (env "n") := by tauto
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : P.pow x (env "n" + -1) = P.pow x (env "n") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "n" + ((-1 : ℤ) : 𝕜)) = env "n" + ((-1 : ℤ) : 𝕜))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | tauto | ring1 | (simp only [r5]; field_simp; ring1)

theorem rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors_holds_real : rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.heads],
    fun E _ => shared_log_function1_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E) _⟩

theorem rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm_holds_complex : rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.heads])
    (fun E _ => branchCutsAreThin_of_within_of_hasNonzeroDerivativeNear (x := "x") (by decide) fun env hc t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have hn := ne_zero_of_conditionHoldsWithPowers hc "n" (by simp [rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm])
      have hC : env "c" ≠ 0 := by
        have h := hF (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (by decide)
        intro h0
        simpa [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
          FieldInterpretation.complex, h0] using h.self_of_nhds
      exact hasNonzeroDerivativeNear_mul_pow (by decide) (by decide) hC hn (hF _ (by decide)))
    fun E _ => shared_log_function1_of_laws (.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) _

theorem rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors_instance :
    ∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers
      (FieldInterpretation.real.withHeadInterpretation (sharedLogFunctionSample : HeadInterpretation ℝ))
      (PowerExtension.realWithHeads sharedLogFunctionSample) (Function.update sharedLogParameterSample "x" x) rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors.body := by
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
  change 0 < x at hx
  norm_num [rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithoutRealSelectors, rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts, sharedLogParameterSample, sharedLogFunctionSample, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Real.rpow_one, hx, ne_of_gt hx]

theorem rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm_instance :
    (∀ c ∈ rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.conditions, ConditionHoldsWithPrincipalValues
      (FieldInterpretation.complex.withHeadInterpretation sharedLogFunctionSample)
      (PowerExtension.complexWithHeads sharedLogFunctionSample) .complex sharedLogParameterSample c) ∧
    ∀ᶠ x : ℂ in 𝓝 1, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation sharedLogFunctionSample)
      (PowerExtension.complexWithHeads sharedLogFunctionSample) .complex rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.varyingVariables
      (Function.update sharedLogParameterSample "x" x) rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm.body := by
  refine ⟨?_, ?_⟩
  · intro c hc
    have : c = .ne (.var "n") (.int 0) := List.mem_singleton.1 hc
    subst c
    norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, sharedLogParameterSample]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show (1 : ℂ) ∈ Complex.slitPlane by simp)] with x hx
    norm_num [rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByPartsWithMovingLogarithm, rubi03_01_05UnreleasedRule058PolynomialTimesPowerOfFunctionOfLinearTimesLinearInLogOfXPowerByParts, sharedLogParameterSample, sharedLogFunctionSample, HasValueOffCuts,
      ArgumentsHaveValuesOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, evalArgumentsWithPowers, PrincipalDomain.complex,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      Complex.cpow_one, hx, Complex.slitPlane_ne_zero hx]

end OSR.Rubi
