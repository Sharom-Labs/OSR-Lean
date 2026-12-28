module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.DenominatorOf
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RootLeaves
import OSR.Toolkit.ScaledRoot

@[expose] public section
noncomputable section

/-! # Root substitutions at any admissible denominator -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Keep the conditions for the written root substitution, without the order selectors. -/
def rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution with
    id := "integration.rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:100"
    conditions := [.int (.var "n"),
    .rat (.var "m"),
    .ne (.var "c") (.int 0)] }

noncomputable def rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.x rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.conditions rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.body rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.result
      rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.integrals rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"c", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 2) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) (hc _ (List.mem_of_getElem? (i := 0)
    rfl)))) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- A defined source at x = 1 with zero binomial order. -/
example :
    let env : String → ℝ := fun key => if key = "m" then 1 else if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution.conditions := by
  norm_num [rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitutionWithRationalDenominator, rubi01_01_03_02Rule065XPowerTimesBinomialPowerSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨⟨(1 : ℤ), by norm_num⟩, ⟨(1 : ℚ), by norm_num⟩⟩


/-- Keep the conditions for the written root substitution, without the order selectors. -/
def rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution with
    id := "integration.rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:105"
    conditions := [.rat (.var "n")] }

noncomputable def rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.x rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.conditions rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.body rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.result
      rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.integrals rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.root_pow K r))) (.var rfl) (by decide))

theorem rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- A defined source at x = 1 with zero binomial order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 1 else if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution.conditions := by
  norm_num [rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitutionWithRationalDenominator, rubi01_01_03_02Rule079XPowerTimesBinomialPowerSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(1 : ℚ), by norm_num⟩


/-- Keep the conditions for the written root substitution, without the order selectors. -/
def rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:106"
    conditions := [.rat (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.x rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.result
      rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.integrals rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.substs := by
  refine substitutionHoldsForAllExponents_root_of_denominator_two_mul_n K A L D (by decide)
    (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env v y k j hk hy hd hp hn => ?_
  have hc : ∀ s, s ≠ "x" → EqualValues I P (Function.update env "x" v) (Function.update env "x" y)
      (.var s) (.var s) := fun s hs =>
    .var ((Function.update_of_ne hs _ _).trans (Function.update_of_ne hs _ _).symm)
  refine .mul_right ?_ (.pow (.app2 .add (hc "a2" (by decide)) (.app2 .mul (hc "b2" (by decide)) hn))
    (hc "p" (by decide)) (by decide))
  refine .mul_right ?_ (.pow (.app2 .add (hc "a1" (by decide)) (.app2 .mul (hc "b1" (by decide)) hn))
    (hc "p" (by decide)) (by decide))
  intro h
  obtain ⟨d₁, e₁⟩ := hd _ rfl
  obtain ⟨h₀, h₀'⟩ := hp "m" (by decide) (by simpa [Expr.closed, evalWithPowers] using h.2.2)
  obtain ⟨d₂, e₂⟩ := evalWithPowers_pow_shifted_exponent (k := j) (e := .app2 .add (.app2 .mul (denominatorHeadExpression twoTimesN)
    (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))
    K (Function.update_self "x" y env) hy ⟨⟨d₁, trivial, trivial⟩, trivial, trivial⟩ (by
      simp only [evalWithPowers_add, evalWithPowers_mul, evalWithPowers_int, evalWithPowers_var, e₁]
      rw [Function.update_of_ne (by decide), hk]
      push_cast
      ring) h₀
  refine ⟨d₂, ?_⟩
  rw [e₂, h₀', show evalWithPowers I P (Function.update env "x" v) (.pow (.var "x") (.var "m")) =
    P.pow v (env "m") by simp [evalWithPowers]]
  field_simp

theorem rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

theorem rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE => rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)⟩

/-- A defined source at x = 1 with zero binomial order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then 1 else if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution.conditions := by
  norm_num [rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator, rubi01_01_03_02Rule080XPowerTimesTwoBinomialPowersSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(2 : ℚ), by norm_num⟩


/-- In the real scaled root, either the binomial order is integral or the source forces `c x > 0`. -/
def rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution with
    id := "integration.rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:101"
    conditions := [.rat (.var "m"), .ne (.var "c") (.int 0), .or (.int (.var "n")) (.nint (.var "m"))] }

noncomputable def rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads : List HeadSemantics := [Heads.denominator]

theorem rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads, Heads.denominator], fun E hE =>
    substitutionHoldsForAllExponents_root (g := .app2 .mul (.var "c") (.var "x")) (m := "m")
      (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
      (hE Heads.denominator (by simp [rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.heads]) _ rfl)
      (.inr (.inl ⟨"c", by decide, by decide, fun _ hc =>
        env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide)
      (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2) fun env hc q v y w r =>
      have branch := hc _ (List.mem_of_getElem? (i := 2) rfl)
      have hc0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))
      have leaf {b : String} (hb : b ≠ "x") := branch.elim
        (fun hn => EqualValues.mul_pow_integer_parameter_of_scaled_root_substitution
          (PowerDerivativeLaws.realWithHeads E) (d := b) r hc0 hn (hdx := hb))
        (fun hm => EqualValues.scaled_pow (b := b) r
          (fun ⟨k, h⟩ => hm.2 ⟨k, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 h⟩) hb)
      .mul_right (.mul_right (.root_pow (PowerDerivativeLaws.realWithHeads E) r)
        (.pow (.app2 _ (.var rfl) (leaf (b := "b1") (by decide))) (.var rfl) (by decide)))
        (.pow (.app2 _ (.var rfl) (leaf (b := "b2") (by decide))) (.var rfl) (by decide))⟩

/-- At x = 1 the integer source order need not be excluded. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution.conditions := by
  norm_num [rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitutionWithRationalDenominator, rubi01_01_03_02Rule066XPowerTimesTwoBinomialPowersSubstitution, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨⟨(1 : ℚ), by norm_num⟩, .inl ⟨(1 : ℤ), by norm_num⟩⟩

end OSR.Rubi
