module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReadsDerivative
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.DefinedCondition
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public noncomputable section

/-! # Product and denominator-root substitutions without order selectors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_product_power {E : HeadInterpretation ℝ} {v w p : ℝ}
    (hv : (PowerExtension.realWithHeads E).powDefined v p)
    (hw : (PowerExtension.realWithHeads E).powDefined w p) :
    (PowerExtension.realWithHeads E).powDefined (v*w) p ∧
      (v*w)^p = v^p * w^p := by
  by_cases h : ∃ n : ℤ, p = n
  · let L := InterpretationLaws.realWithHeads E
    obtain ⟨n, rfl⟩ := h
    have hd := L.pow.int_defined (v*w) n (mul_ne_zero (L.pow.ne_zero _ _ hv) (L.pow.ne_zero _ _ hw))
    exact ⟨hd, (L.mul_pow_of_integer_exponent ⟨n, rfl⟩ hd).2.2⟩
  · have hv' := hv.resolve_right fun h' => h h'.2
    have hw' := hw.resolve_right fun h' => h h'.2
    exact ⟨Or.inl (mul_pos hv' hw'), Real.mul_rpow hv'.le hw'.le⟩

def rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder : CalculusRule :=
  { rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution with
    id := "integration.rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder"
    legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:26"
    conditions := [] }

noncomputable def rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.heads : List HeadSemantics := [Heads.derivative]

theorem rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder_holds_of_laws {E : HeadInterpretation ℝ} (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E)
    (PowerExtension.realWithHeads E)) (rd : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.conditions rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.body rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.result rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.integrals rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.substs := by
  let P := PowerExtension.realWithHeads E
  refine L.substitution_holds_for_two_unknown_functions rd (fun env => 1) (fun env => 1) (fun env => env "k")
    (fun env hc x h v w v' w' ev ew ev' ew' => ?_) (fun env w h => ?_) fun env hc v z => ?_
  · simp only [rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder, rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution] at hc h ⊢
    read_powers at hc h ⊢
    simp only [← ev, ← ew, ← ev', ← ew'] at h ⊢
    clear ev ew ev' ew'
    generalize env "k" = k, env "a" = a, env "b" = b, env "p" = p, env "m" = m at *
    have hv := h.2.1.1.2
    have hw := h.2.1.2.2
    have pv : P.powDefined v 1 ∧ P.pow v 1 = v := L.pow_one_exponent (L.pow.ne_zero _ _ hv)
    have pw : P.powDefined w 1 ∧ P.pow w 1 = w := L.pow_one_exponent (L.pow.ne_zero _ _ hw)
    obtain ⟨d, e⟩ := real_product_power hv hw
    have e2 : a + b * P.pow v p * P.pow w p = a + b * P.pow (P.pow v 1 * P.pow w 1) p := by
      rw [pv.2, pw.2, mul_assoc]
      exact congrArg (fun z => a + b*z) e.symm
    rw [← pv.2, ← pw.2] at d
    rw [e2] at h ⊢
    have i1 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hv)
    have i2 := mul_inv_cancel₀ (L.pow.ne_zero _ _ hw)
    refine ⟨by tauto, pv.1, pw.1, ⟨⟨h.2.1.1.1, h.2.1.2.1⟩, by rw [pv.2, pw.2]⟩, by tauto, ?_⟩
    generalize P.pow (a + b * _) m = M
    rw [pv.2, pw.2]
    linear_combination -k * M * w * v' * i1 - k * M * v * w' * i2
  · read_powers at h ⊢
    refine (L.eventually_powDefined (f := id) continuousAt_id h.1).and ?_
    apply L.eventually_powDefined (f := fun u => env "a" + env "b" * P.pow u (env "p")) _ h.2
    exact continuousAt_const.add (continuousAt_const.mul (L.pow_continuousAt (f := id) continuousAt_id h.1))
  · simp only [rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder, rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution] at hc ⊢
    read_powers at hc ⊢

theorem rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.heads rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder.heads]) hE)⟩

def rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder : CalculusRule :=
  { rubi09_03Rule055XPowerTimesFunctionSubstitution with
    id := "integration.rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder"
    legacyId := some "rubi:9 Miscellaneous/9.3 Miscellaneous integration rules:51"
    conditions := [.rat (.var "m")] }

noncomputable def rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.heads : List HeadSemantics := [Heads.denominator]

theorem rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.x rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.conditions rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.body rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.result
      rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.integrals rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.fn _ (.cons (.variable_of_root_substitution K r) .nil))

theorem rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.heads rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.heads, Heads.denominator], fun E hE => rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.heads]) _ rfl)⟩

theorem rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.heads rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.heads, Heads.denominator], fun E hE => rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder.heads]) _ rfl)⟩

/-- Both unknown functions can be constant at 1 and the source powers have nonintegral order. -/
noncomputable def realProductSubstitutionSampleHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(Heads.derivative.sym, Heads.derivativeMeaning)] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

theorem rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder_instance_real :
    let R := rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder
    let I := FieldInterpretation.real.withHeadInterpretation realProductSubstitutionSampleHeads
    let P := PowerExtension.realWithHeads realProductSubstitutionSampleHeads
    let env : String → ℝ := fun n => if n = "p" then 1/2 else 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers I P (Function.update env "x" x) R.body := by
  norm_num [rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitutionAtAnyRealOrder, rubi09_03Rule029SumOfFunctionAndDerivativeTimesPowerOfLinearInFunctionSubstitution, realProductSubstitutionSampleHeads,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, PowerExtension.realWithHeads, Real.one_rpow, Expr.closed, DefinedSomewhere,
    Defined, DefinedArguments, evalBodiesAsFunctions, evalBodies, eval, evalArguments,
    Heads.derivative, Heads.derivativeMeaning, HeadInterpretation.ofList, lookupMeaning, differentiableAt_const]

noncomputable def rationalSubstitutionSampleHeads {K : Type} [RCLike K] : HeadInterpretation K :=
  { HeadInterpretation.ofList [(Heads.denominator.sym, Heads.unaryRationalHeadMeaning fun q => q.den)] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

theorem rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder_instance_real :
    let R := rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder
    let I := FieldInterpretation.real.withHeadInterpretation rationalSubstitutionSampleHeads
    let P := PowerExtension.realWithHeads rationalSubstitutionSampleHeads
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers I P env c) ∧
      ∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers I P (Function.update env "x" x) R.body := by
  constructor
  · norm_num [rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
    exact ⟨1, by norm_num⟩
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    norm_num [rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder, rubi09_03Rule055XPowerTimesFunctionSubstitution,
      DefinedWithPowers, DefinedArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      evalWithPowers, evalArgumentsWithPowers, rationalSubstitutionSampleHeads, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.real, hx]

theorem rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder_instance_complex :
    let R := rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder
    let I := FieldInterpretation.complex.withHeadInterpretation rationalSubstitutionSampleHeads
    let P := PowerExtension.complexWithHeads rationalSubstitutionSampleHeads
    let env : String → ℂ := fun _ => 1
    (∀ c ∈ R.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      ∀ᶠ x in 𝓝 (1 : ℂ), HasValueOffCuts I P .complex R.varyingVariables (Function.update env "x" x) R.body := by
  constructor
  · norm_num [rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues, DefinedWithPowers, HasValueOffCuts, evalWithPowers]
    exact ⟨1, by norm_num⟩
  · have hp : ∀ᶠ x : ℂ in 𝓝 1, x ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    filter_upwards [hp] with x hx
    norm_num [rubi09_03Rule055XPowerTimesFunctionSubstitutionAtAnyRationalOrder, rubi09_03Rule055XPowerTimesFunctionSubstitution,
      DefinedWithPowers, DefinedArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
      evalWithPowers, evalArgumentsWithPowers, rationalSubstitutionSampleHeads, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.complex, hx, Complex.slitPlane_ne_zero hx, PrincipalDomain.complex, CalculusRule.varyingVariables, Expr.variesWith, Expr.varList]

end OSR.Rubi
