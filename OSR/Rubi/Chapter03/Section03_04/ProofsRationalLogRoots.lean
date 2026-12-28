module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.StatedRules001To038AndUnreleasedRule039
public import OSR.Rubi.Chapter03.Section03_04.StatedRules006To027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution

@[expose] public noncomputable section

/-! # Logarithm substitution at rational root orders, including integers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

def binomialLogRationalRootSample {K : Type} [Field K] (s : String) : K :=
  if s = "b" ∨ s = "g" ∨ s = "e" ∨ s = "n" ∨ s = "m" ∨ s = "s" ∨ s = "r" then 0 else 1

def rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder : CalculusRule :=
  { rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution with
    id := "integration.rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:31"
    conditions := [.rat (.var "n")] }

def rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.x rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.result
      rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.integrals rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl)
    (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_instance_real :
    (∀ c ∈ rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPowers .real .real binomialLogRationalRootSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update binomialLogRationalRootSample "x" v) rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, binomialLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution, binomialLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, Real.one_rpow, hv.ne', hv]

theorem rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_instance_complex :
    (∀ c ∈ rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex binomialLogRationalRootSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.varyingVariables (Function.update binomialLogRationalRootSample "x" v) rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, binomialLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule006PowerOfLinearInLogOfBinomialPowerSubstitution, binomialLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.one_cpow, Complex.slitPlane_ne_zero hv, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv]

def rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder : CalculusRule :=
  { rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution with
    id := "integration.rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:32"
    conditions := [.rat (.var "n")] }

def rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.x rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.result
      rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.integrals rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K
    r))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_instance_real :
    (∀ c ∈ rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPowers .real .real binomialLogRationalRootSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update binomialLogRationalRootSample "x" v) rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, binomialLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution, binomialLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, Real.one_rpow, hv.ne', hv]

theorem rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_instance_complex :
    (∀ c ∈ rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex binomialLogRationalRootSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.varyingVariables (Function.update binomialLogRationalRootSample "x" v) rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, binomialLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule013XPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution, binomialLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.one_cpow, Complex.slitPlane_ne_zero hv, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv]

def rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder : CalculusRule :=
  { rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution with
    id := "integration.rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:33"
    conditions := [.rat (.var "m"), .int (.var "n")] }

def rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_with_nonzero_scale {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.x (rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions ++ [.ne (.var "h") (.int 0)]) rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.result
      rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.integrals rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"h", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl)))) (.var rfl) (by decide))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (hc _
    (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

private theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.x rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.result
      rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.integrals rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.substs := by
  intro env hc t hF
  have h := hF.self_of_nhds
  simp only [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution, DefinedWithPowers, Expr.closed, Bool.false_eq_true,
    false_and, false_or, true_and, evalWithPowers, Function.update_self, Function.update_of_ne,
    ne_eq, String.reduceEq, not_false_eq_true] at h
  have hh : env "h" ≠ 0 := fun hz => (K.ne_zero _ _ h.1.1) (by rw [hz, zero_mul])
  refine rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_with_nonzero_scale K A _L D env (fun c hc' => ?_) t hF
  rcases List.mem_append.1 hc' with hc' | hc'
  · exact hc c hc'
  · obtain rfl := List.mem_singleton.1 hc'
    simpa [DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers] using hh

theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_instance_real :
    (∀ c ∈ rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPowers .real .real binomialLogRationalRootSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update binomialLogRationalRootSample "x" v) rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, binomialLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution, binomialLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, Real.one_rpow, hv.ne', hv]

theorem rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_instance_complex :
    (∀ c ∈ rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex binomialLogRationalRootSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.varyingVariables (Function.update binomialLogRationalRootSample "x" v) rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, binomialLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule022XPowerTimesLinearPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution, binomialLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.one_cpow, Complex.slitPlane_ne_zero hv, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv]

def rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder : CalculusRule :=
  { rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution with
    id := "integration.rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder"
    legacyId := some "rubi:3 Logarithms/3.4 u (a+b log(c (d+e x^m)^n))^p:38"
    conditions := [.rat (.var "m"), .int (.var "n"), .int (.var "s")] }

def rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_with_nonzero_scale {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.x (rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions ++ [.ne (.var "h") (.int 0)]) rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.result
      rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.integrals rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"h", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))) (hc _ (List.mem_of_getElem? (i := 1)
    rfl)))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

private theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.x rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.result
      rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.integrals rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.substs := by
  intro env hc t hF
  have h := hF.self_of_nhds
  simp only [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution, DefinedWithPowers, Expr.closed, Bool.false_eq_true,
    false_and, false_or, true_and, evalWithPowers, Function.update_self, Function.update_of_ne,
    ne_eq, String.reduceEq, not_false_eq_true] at h
  have hh : env "h" ≠ 0 := fun hz => (K.ne_zero _ _ h.1.1) (by rw [hz, zero_mul])
  refine rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_with_nonzero_scale K A _L D env (fun c hc' => ?_) t hF
  rcases List.mem_append.1 hc' with hc' | hc'
  · exact hc c hc'
  · obtain rfl := List.mem_singleton.1 hc'
    simpa [DefinedWithPowers, evalWithPowers, ConditionHoldsWithPowers] using hh

theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_instance_real :
    (∀ c ∈ rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPowers .real .real binomialLogRationalRootSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update binomialLogRationalRootSample "x" v) rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, binomialLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution, binomialLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, Real.one_rpow, hv.ne', hv]

theorem rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder_instance_complex :
    (∀ c ∈ rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex binomialLogRationalRootSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.varyingVariables (Function.update binomialLogRationalRootSample "x" v) rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, binomialLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hX] with v hv
    norm_num [rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitutionWithRationalRootOrder, rubi03_04Rule034XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfBinomialPowerSubstitution, binomialLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.one_cpow, Complex.slitPlane_ne_zero hv, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv]

end OSR.Rubi
