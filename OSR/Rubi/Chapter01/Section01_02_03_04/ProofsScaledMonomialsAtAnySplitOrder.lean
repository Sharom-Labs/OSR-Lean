module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
import OSR.Toolkit.PositiveMonomialSplit
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Monomial normalization at a positive scale and arbitrary split order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem arbitrary_scaled_monomial_real (E : HeadInterpretation ℝ) {f t m : ℝ}
    (hf : 0 < f) (hm : ¬ ∃ j : ℤ, m = j)
    (h : (PowerExtension.realWithHeads E).powDefined (f * t) m) :
    ArbitraryMonomialSplit (P := PowerExtension.realWithHeads E) f t := by
  rcases h with h | ⟨_, h⟩
  · exact arbitraryMonomialSplit_real E hf (pos_of_mul_pos_right h hf.le)
  · exact (hm h).elim

abbrev arbitrarySplitConditions : List Condition :=
  [.defined (.fn "k" (.args [.var "m"])), .gt (.var "f") (.int 0), .nint (.var "m")]

private theorem real_pos_scale_split_holds (E : HeadInterpretation ℝ) {cs : List Condition} {F H : Expr}
    (ts : List (String × Expr)) (hsubs : allSubstitutionsAreConditions (arbitrarySplitConditions ++ cs) ts = true)
    (hF : expressionIsMember (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (factorsOfProductAndQuotient F) = true)
    (hH : samePerm (factorsOfProductAndQuotient H)
      (.pow (.var "x") (.var "m") :: (factorsWithoutExpression
        (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (factorsOfProductAndQuotient F)).map (putVars ts)) = true) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" (arbitrarySplitConditions ++ cs) F
      (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.fn "k" (.args [.var "m"])))
        (.pow (.app2 .mul (.var "f") (.var "x")) (fracPart "k" (.var "m"))))
        (.pow (.pow (.var "x") (fracPart "k" (.var "m"))) (.int (-1)))) (.var "I1")) [("I1", H)] :=
  (InterpretationLaws.realWithHeads E).reductionHolds_arbitrary_monomial_split ts hsubs hF hH
    (fun env hc x _ h => arbitrary_scaled_monomial_real E (by simpa [exprValue, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hc.2.1.2.2) hc.2.2.1.2 h)
    (fun env hc => hc.1) (fun env hc x y => Real.rpow_add (by simpa [exprValue, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hc.2.1.2.2) x y)

/-- The literal prefactor at a positive scale, with no integer restriction on `k(m)`. -/
def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder : CalculusRule :=
  { rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:5"
    conditions := arbitrarySplitConditions ++ [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder_holds_real :
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.heads, AllHeadsHaveMeaning], fun E _ =>
    real_pos_scale_split_holds E (F := rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.body) (H := rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.integrals.head!.2) (cs := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]) [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide) (by decide)⟩

/-- The literal prefactor at a positive scale, with no integer restriction on `k(m)`. -/
def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder : CalculusRule :=
  { rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:6"
    conditions := arbitrarySplitConditions ++ [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder_holds_real :
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.heads, AllHeadsHaveMeaning], fun E _ =>
    real_pos_scale_split_holds E (F := rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.body) (H := rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder.integrals.head!.2) (cs := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))]) [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide) (by decide)⟩

/-- The literal prefactor at a positive scale, with no integer restriction on `k(m)`. -/
def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder : CalculusRule :=
  { rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:99"
    conditions := arbitrarySplitConditions }

noncomputable def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder_holds_real :
    rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.heads, AllHeadsHaveMeaning], fun E _ =>
    real_pos_scale_split_holds E (F := rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.body) (H := rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.integrals.head!.2) (cs := []) [] (by decide) (by decide) (by decide)⟩

/-- The literal prefactor at a positive scale, with no integer restriction on `k(m)`. -/
def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder : CalculusRule :=
  { rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting with
    id := "integration.rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:102"
    conditions := arbitrarySplitConditions ++ [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))] }

noncomputable def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder_holds_real :
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder.heads .real :=
  ⟨by simp [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder.heads, AllHeadsHaveMeaning], fun E _ =>
    real_pos_scale_split_holds E (F := rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder.body) (H := rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder.integrals.head!.2) (cs := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n"))]) [("mn", .app2 .mul (.int (-1)) (.var "n"))] (by decide) (by decide) (by decide)⟩

/-- The literal prefactor at a positive scale, with no integer restriction on `k(m)`. -/
def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder : CalculusRule :=
  { rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:80"
    conditions := [.defined (.fn "k" (.args [.var "m"])), .gt (.var "f") (.int 0), .nint (.var "n"),
      .eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.heads : List HeadSemantics := []

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder_holds_complex :
    rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.HoldsForAllExponentsWithHeads rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.heads, AllHeadsHaveMeaning], fun E _ =>
    (InterpretationLaws.complexWithHeads E).reductionHolds_arbitrary_monomial_split
      (cs := rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.conditions) (F := rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.body)
      (H := rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder.integrals.head!.2) [("n2", .app2 .mul (.int 2) (.var "n"))] (by decide) (by decide) (by decide)
      (fun env hc x hx _ => by
        obtain ⟨-, hi, hr⟩ := hc.2.1.2.2
        have hslit : x ∈ Complex.slitPlane := by
          have hh := (InterpretationLaws.complexWithHeads E).powDefined_x_of_pow_occurs
            (by decide : "n" ≠ "x") hx (by decide)
          rcases hh with h | ⟨_, h⟩
          · exact h
          · exact (hc.2.2.1.2 h).elim
        have hreal : ((env "f").re : ℂ) = env "f" := by
          apply Complex.ext
          · simp
          · simpa [exprValue] using hi.symm
        rw [← hreal]
        exact arbitraryMonomialSplit_complex E (by simpa [exprValue] using hr) hslit)
      (fun env hc => hc.1)
      (fun env hc x y => Complex.cpow_add x y (fun h => by
        have hp : 0 < (env "f").re := by simpa [exprValue] using hc.2.1.2.2.2.2
        simp [h] at hp))⟩

noncomputable def splitSampleHead {𝕜 : Type} [Field 𝕜] : HeadInterpretation 𝕜 :=
  { HeadInterpretation.none with fn := fun _ _ => 2⁻¹, fnDefined := fun _ _ => True }

noncomputable def splitSampleReal (k : String) : ℝ :=
  if k = "m" then 3⁻¹ else if k = "n2" then 2 else if k = "mn" then -1 else 1

noncomputable def splitSampleComplex (k : String) : ℂ :=
  if k = "n" then 2⁻¹ else if k = "m" then -(2⁻¹) else 1

private theorem third_not_integer : ¬ ∃ j : ℤ, (3⁻¹ : ℝ) = j := by
  rintro ⟨j, hj⟩
  have hj' : (1 : ℝ) = 3 * j := by linarith [show (3⁻¹ : ℝ) = 1 / 3 by ring]
  have : (1 : ℤ) = 3 * j := by exact_mod_cast hj'
  omega

private theorem half_not_complex_integer : ¬ ∃ j : ℤ, (2⁻¹ : ℂ) = j := by
  rintro ⟨j, hj⟩
  have hj' : (1 : ℂ) = 2 * j := by linear_combination 2 * hj
  have : (1 : ℤ) = 2 * j := by exact_mod_cast hj'
  omega

theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder_instance :
    let E : HeadInterpretation ℝ := splitSampleHead
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P splitSampleReal c) ∧
      DefinedWithPowers I P splitSampleReal r.body := by
  norm_num [rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAtPositiveScaleWithAnySplitOrder, rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting, arbitrarySplitConditions,
    splitSampleReal, splitSampleHead, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff,
    Real.one_rpow, Complex.one_cpow, Complex.mem_slitPlane_iff]
  intro j hj
  exact third_not_integer ⟨j, by simpa [one_div] using hj⟩

theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder_instance :
    let E : HeadInterpretation ℝ := splitSampleHead
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P splitSampleReal c) ∧
      DefinedWithPowers I P splitSampleReal r.body := by
  norm_num [rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAtPositiveScaleWithAnySplitOrder, rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting, arbitrarySplitConditions,
    splitSampleReal, splitSampleHead, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff,
    Real.one_rpow, Complex.one_cpow, Complex.mem_slitPlane_iff]
  intro j hj
  exact third_not_integer ⟨j, by simpa [one_div] using hj⟩

theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder_instance :
    let E : HeadInterpretation ℝ := splitSampleHead
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P splitSampleReal c) ∧
      DefinedWithPowers I P splitSampleReal r.body := by
  norm_num [rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder, rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting, arbitrarySplitConditions,
    splitSampleReal, splitSampleHead, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff,
    Real.one_rpow, Complex.one_cpow, Complex.mem_slitPlane_iff]
  intro j hj
  exact third_not_integer ⟨j, by simpa [one_div] using hj⟩

theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder_instance :
    let E : HeadInterpretation ℝ := splitSampleHead
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P splitSampleReal c) ∧
      DefinedWithPowers I P splitSampleReal r.body := by
  norm_num [rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAtPositiveScaleWithAnySplitOrder, rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting, arbitrarySplitConditions,
    splitSampleReal, splitSampleHead, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, PowerExtension.real, intValue?_eq_some_iff,
    Real.one_rpow, Complex.one_cpow, Complex.mem_slitPlane_iff]
  intro j hj
  exact third_not_integer ⟨j, by simpa [one_div] using hj⟩

theorem rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder_instance :
    let E : HeadInterpretation ℂ := splitSampleHead
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P splitSampleComplex c) ∧
      DefinedWithPowers I P splitSampleComplex r.body := by
  norm_num [rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewritingAtPositiveScaleWithAnySplitOrder, rubi01_02_03_04Version4_16Rule080XPowerTimesTwoBinomialPowersRewriting, arbitrarySplitConditions,
    splitSampleComplex, splitSampleHead, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, intValue?_eq_some_iff,
    Real.one_rpow, Complex.one_cpow, Complex.mem_slitPlane_iff]
  intro j hj
  exact half_not_complex_integer ⟨j, by simpa [one_div] using hj⟩

end OSR.Rubi
