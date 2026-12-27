module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter04.Section04_05_02_01.StatedRules001To048
import Mathlib.Data.String.Basic
import OSR.Toolkit.WeightedIntegral

@[expose] public noncomputable section

/-! # Pulling out the scale of a cosecant binomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- At zero slope the second base and its normalized value are both constants.
Test the split on those constants, rather than imposing a branch-independent law. -/
def cosecantConstantScaleCheck : Condition :=
  let c := Expr.var "c"
  let d := Expr.var "d"
  let n := Expr.var "n"
  let s := Expr.app1 .csc (.var "e")
  .eq (.pow (.app2 .add c (.app2 .mul d s)) n)
    (.app2 .mul (.pow c n) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul d (.pow c (.int (-1)))) s)) n))

/-- A nonzero scale can be split off for integral orders, positive scales, or a
constant second factor for which the split is defined and exact. -/
def rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition : CalculusRule :=
  { rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition"
    conditions := [.ne (.var "c") (.int 0), .or (.int (.var "n")) <| .or (.gt (.var "c") (.int 0)) <|
      .or (.eq (.var "d") (.int 0)) (.eq (.var "f") (.int 0)),
      .or (.int (.var "n")) <| .or (.gt (.var "c") (.int 0)) <|
        .or (.eq (.var "d") (.int 0)) cosecantConstantScaleCheck]
    description := "Pull out the nonzero cosecant-binomial scale for integral orders, positive scales, or a safe constant binomial" }

private theorem cosecant_binomial_normalization {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P)
    (onePower : ∀ n, P.powDefined 1 n ∧ P.pow 1 n = 1) :
    let r := rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition
    ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hC := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hN := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hF0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  simp only [rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition,
    rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [cosecantConstantScaleCheck, TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hF hC hN hF0 ⊢
  obtain ⟨⟨hsc, hA⟩, _, hB⟩ := hF
  let s := I.fn .csc (env "e" + env "f" * x)
  let v := 1 + env "d" * (env "c")⁻¹ * s
  have he : env "c" * v = env "c" + env "d" * s := by dsimp [v]; field_simp
  have hB' : P.powDefined (env "c" * v) (env "n") := he.symm ▸ hB
  have split : P.powDefined (env "c") (env "n") ∧ P.powDefined v (env "n") ∧
      P.pow (env "c" + env "d" * s) (env "n") = P.pow (env "c") (env "n") * P.pow v (env "n") := by
    by_cases h : (∃ k : ℤ, env "n" = k) ∨ I.lt 0 (env "c")
    · have hV := U _ _ _ h hB'
      obtain ⟨hConst, hsplit⟩ := L.alg.mul_base _ _ _ h hB' hV
      rw [he] at hsplit
      exact ⟨hConst, hV, hsplit⟩
    by_cases hd : env "d" = 0
    · obtain ⟨hd1, hd2⟩ := onePower (env "n")
      simpa [hd, v, hd2] using And.intro (by simpa [hd] using hB) (hd1 : P.powDefined 1 (env "n"))
    have hf := ((hN.resolve_left (fun hn => h (.inl hn))).resolve_left (fun hp => h (.inr hp))).resolve_left hd
    have heq := ((hF0.resolve_left (fun hn => h (.inl hn))).resolve_left (fun hp => h (.inr hp))).resolve_left hd
    simpa [v, s, hf] using And.intro heq.2.1.1 (And.intro heq.2.1.2.2 heq.2.2)
  obtain ⟨hConst, hV, hsplit⟩ := split
  refine ⟨hConst, ⟨⟨⟨hC, hsc⟩, hV⟩, hsc, hA⟩, ?_, hasDerivAt_const _ _⟩
  rw [hsplit]
  ring

theorem rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition_holds_real :
    rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition.HoldsForAllExponents .real :=
  cosecant_binomial_normalization InterpretationLaws.real PowerDefinedOfPositiveScaleLaw.real fun _ =>
    ⟨.inl zero_lt_one, Real.one_rpow _⟩

theorem rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition_holds_off_all_cuts :
    rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition.HoldsOffAllCuts .complex :=
  cosecant_binomial_normalization InterpretationLaws.complex PowerDefinedOfPositiveScaleLaw.complex fun _ =>
    ⟨.inl Complex.one_mem_slitPlane, Complex.one_cpow _⟩

open OSR.Calculus in
/-- `rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
@[expose]
def rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleConditionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition.withConstantsOffCut with id := "integration.rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleConditionWithConstantsOffCut" }

/-- The heads of `rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleConditionWithConstantsOffCut`. -/
@[expose]
noncomputable def rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleConditionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: []

theorem rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleConditionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleConditionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleConditionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut_of_no_heads rfl (by decide) (by decide) rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition_holds_off_all_cuts

def cosecantScaleSample (s : String) : ℝ :=
  if s = "n" then 0 else if s = "e" then Real.pi / 2 else if s = "c" then -2 else 1

/-- The integral order zero is allowed even for a negative scale. -/
theorem rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition_instance :
    let r := rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition
    let E := Function.update cosecantScaleSample "x" 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real E c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real E r.body ∧
      ∀ i ∈ r.integrals, DefinedWithPowers FieldInterpretation.real PowerExtension.real E i.2 := by
  have L := InterpretationLaws.real
  simp only [rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition,
    rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, L.conditionHoldsWithPowers_iff_conditionHolds]
  simp only [L.evalWithPowers_eq_exprValue_and_defined_iff]
  norm_num [TermIsDefined, exprValue, ConditionHolds, Expr.closed, cosecantScaleSample,
    FieldInterpretation.real, PowerExtension.real, RealFunctions.csc, Real.sin_pi_div_two]
  have h : ∃ z : ℤ, (0 : ℝ) = z := ⟨0, by simp⟩
  exact ⟨⟨h, .inl h⟩, h⟩

/-- The same zero-order example, viewed over ℂ. -/
theorem rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition_instance_complex :
    let r := rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition
    let E := Function.update (fun s => (cosecantScaleSample s : ℂ)) "x" 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex E c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex E r.body ∧
      ∀ i ∈ r.integrals, DefinedWithPowers FieldInterpretation.complex PowerExtension.complex E i.2 := by
  have L := InterpretationLaws.complex
  have hsin : Complex.sin ((Real.pi : ℂ) / 2) = 1 := by
    exact_mod_cast Real.sin_pi_div_two
  simp only [rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewritingWithScaleCondition,
    rubi04_05_02_01Rule001TwoPowersOfLinearInCscRewriting, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, L.conditionHoldsWithPowers_iff_conditionHolds]
  simp only [L.evalWithPowers_eq_exprValue_and_defined_iff]
  norm_num [TermIsDefined, exprValue, ConditionHolds, Expr.closed, cosecantScaleSample,
    FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.csc, hsin, Complex.mem_slitPlane_iff]
  have h : ∃ z : ℤ, (0 : ℂ) = z := ⟨0, by simp⟩
  exact ⟨⟨h, .inl h⟩, h⟩

end OSR.Rubi
