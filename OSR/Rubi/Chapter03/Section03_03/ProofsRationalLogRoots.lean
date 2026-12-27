module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.StatedRules016To062AndUnreleasedRules055To060
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution

@[expose] public noncomputable section

/-! # Logarithm substitution at rational root orders, including integers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

def affineLogRationalRootSample {K : Type} [Field K] (s : String) : K :=
  if s = "b" ∨ s = "g" ∨ s = "e" ∨ s = "n" ∨ s = "m" ∨ s = "s" ∨ s = "r" then 0 else 1

def rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder : CalculusRule :=
  { rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution with
    id := "integration.rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder"
    legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:54"
    conditions := [.rat (.var "r")] }

def rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.x rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.conditions rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.body rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.result
      rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.integrals rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1
    _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_of_root_substitution K r))) (.var
    rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_instance_real :
    (∀ c ∈ rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPowers .real .real affineLogRationalRootSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update affineLogRationalRootSample "x" v) rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder, affineLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hX] with v hv
    norm_num [rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder, rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, affineLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, Real.one_rpow, hv.ne', hv]

theorem rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_instance_complex :
    (∀ c ∈ rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex affineLogRationalRootSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.varyingVariables (Function.update affineLogRationalRootSample "x" v) rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder, affineLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hX] with v hv
    norm_num [rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder, rubi03_03Rule020BinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, affineLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.one_cpow, Complex.slitPlane_ne_zero hv, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv]

def rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder : CalculusRule :=
  { rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution with
    id := "integration.rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder"
    legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:56"
    conditions := [.rat (.var "r")] }

def rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.x rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.conditions rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.body rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.result
      rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.integrals rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.variable_of_root_substitution K r))) (.var rfl) (by decide)))))) (.var rfl) (by decide))

theorem rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads, Heads.denominator], fun E hE => rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.heads]) _ rfl)⟩

theorem rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_instance_real :
    (∀ c ∈ rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPowers .real .real affineLogRationalRootSample c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update affineLogRationalRootSample "x" v) rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder, affineLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.real, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds zero_lt_one
    filter_upwards [hX] with v hv
    norm_num [rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder, rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, affineLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_zero, Real.one_rpow, hv.ne', hv]

theorem rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder_instance_complex :
    (∀ c ∈ rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex affineLogRationalRootSample c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.varyingVariables (Function.update affineLogRationalRootSample "x" v) rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder, affineLogRationalRootSample, ConditionHoldsWithPowers,
      ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers,
      FieldInterpretation.complex, intValue?_eq_some_iff]
    exact ⟨(0 : ℚ), by norm_num⟩
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hX] with v hv
    norm_num [rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionWithRationalRootOrder, rubi03_03Rule027XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, affineLogRationalRootSample, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_zero, Complex.one_cpow, Complex.slitPlane_ne_zero hv, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv]

end OSR.Rubi
