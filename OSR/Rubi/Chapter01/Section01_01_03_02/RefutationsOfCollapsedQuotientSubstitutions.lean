module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules002To112AndUnreleasedRules107To108
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.QuotientByRootOverBinomial
import OSR.Toolkit.RootSubstitution

/-! # Quotient substitutions that collapse to a constant

At a zero intercept, the written monomial divided by its binomial
(or by its binomial roots) can be constant near a perfectly regular
source. The normalized factor `1-b y` or `1-b y^k` is then zero.
For the two-root substitution the opposed-slope equation still holds
when both intercepts vanish. These witnesses use the actual denominator
`k=2` of the written order `p=-1/2`. -/

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private def quotientSample {K : Type} [Field K] (s : String) : K :=
  if s = "a" || s = "a1" || s = "a2" then 0
  else if s = "p" then -1 / 2 else if s = "n" || s = "m" then 2 else 1

private def pairSample {K : Type} [Field K] (s : String) : K :=
  if s = "n" then 1 else quotientSample s

private def quotientDenominatorWitness (K : Type) [Field K] [CharZero K] : HeadInterpretation K :=
  { HeadInterpretation.ofList [(Heads.denominator.sym, Heads.unaryRationalHeadMeaning fun q => q.den)] with
    fn := fun _ _ => 2
    fnDefined := fun _ _ => True }

private theorem witness_rational_reading {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (hI : I.ext = quotientDenominatorWitness K)
    (env : String → K) (hp : env "p" = ((-1 / 2 : ℚ) : K)) :
    ConditionHoldsWithPowers I P env
      (.eq (.fn "k" (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")]))) := by
  have hD : DenominatorHeadHasItsMeaning I := by
    simp [DenominatorHeadHasItsMeaning, hI, quotientDenominatorWitness, HeadInterpretation.GivesMeaning,
      HeadInterpretation.ofList, Heads.denominator, lookupMeaning, Heads.unaryRationalHeadMeaning]
  obtain ⟨hdef, heq⟩ := hD.evalWithPowers_denominator_eq_den (P := P) hp
  refine ⟨?_, hdef, ?_⟩
  · simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, hI,
      quotientDenominatorWitness]
  · rw [heq]
    norm_num [evalWithPowers, evalArgumentsWithPowers, Expr.args, hI, quotientDenominatorWitness]

/-- Keep the quotient rule's written order tests, including the actual denominator. -/
def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten : CalculusRule :=
  { rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution with
    id := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.id ++ "AsWritten"
    conditions := rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.conditions.take 3 ++
      [.gt (.var "p") (.int (-1)), .gt (.int 0) (.var "p")] }

noncomputable def rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.heads : List HeadSemantics :=
  rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads

/-- At `x=1` and `p=-1/2` the source is regular but the residual divides
by zero: the written quotient is `1` and all binomial slopes are `1`. -/
theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten_not_holds_real :
    ¬ rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.heads .real := by
  intro h
  let E := quotientDenominatorWitness ℝ
  have ha : E.Admits HeadSemantics.real rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.heads := by
    intro k hk meaning hm
    simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.heads, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads] at hk
    subst k
    simp [Heads.denominator] at hm
    subst meaning
    simp [E, quotientDenominatorWitness, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList,
      Heads.denominator, lookupMeaning, Heads.unaryRationalHeadMeaning]
  have hs := h.2 E ha
  change SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
    "x" rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.conditions rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.body rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.result rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.integrals rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.substs at hs
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined quotientSample (1 : ℝ) ?_ ?_ ?_ hs
  · intro c hk
    simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (witness_rational_reading (P := PowerExtension.realWithHeads E) rfl quotientSample
        (by norm_num [quotientSample, quotientSample]))
    · exact ⟨trivial, -1 / 2, by norm_num [evalWithPowers, quotientSample, quotientSample]⟩
    all_goals
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, quotientSample, quotientSample,
        E, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, Expr.closed, Complex.cpow_neg_one, Real.rpow_neg_one]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx2 : 0 < x ^ 2 := by positivity
    real_defined [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, quotientSample, quotientSample, hx, hx2, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two]
  · real_defined [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, quotientSample, quotientSample, E, quotientDenominatorWitness,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Real.one_rpow, Real.rpow_neg_one, DefinedArgumentsWithPowers, evalArgumentsWithPowers]

/-- At `x=1` and `p=-1/2` the source is regular but the residual divides
by zero: the written quotient is `1` and all binomial slopes are `1`. -/
theorem rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten_not_holds_complex :
    ¬ rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.heads .complex := by
  intro h
  let E := quotientDenominatorWitness ℂ
  have ha : E.Admits HeadSemantics.complex rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.heads := by
    intro k hk meaning hm
    simp [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten.heads, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution.heads] at hk
    subst k
    simp [Heads.denominator] at hm
    subst meaning
    simp [E, quotientDenominatorWitness, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList,
      Heads.denominator, lookupMeaning, Heads.unaryRationalHeadMeaning]
  refine new_integrand_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl ha rfl quotientSample ?_ (1 : ℂ) ?_ ?_ ?_
  · constants_off_cuts [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, quotientSample, quotientSample, E,
      quotientDenominatorWitness, Complex.mem_slitPlane_iff]
  · intro c hk
    simp only [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (witness_rational_reading (P := PowerExtension.complexWithHeads E) rfl quotientSample
        (by norm_num [quotientSample, quotientSample]))
    · exact ⟨trivial, -1 / 2, by norm_num [evalWithPowers, quotientSample, quotientSample]⟩
    all_goals
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, quotientSample, quotientSample,
        E, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
        intValue?_eq_some_iff, Expr.closed, Complex.cpow_neg_one, Real.rpow_neg_one]
  · have h1 : ∀ᶠ z : ℂ in 𝓝 1, z ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])
    have h2 : ∀ᶠ z : ℂ in 𝓝 1, z ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun z : ℂ => z ^ 2) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h1, h2] with x hx hx2
    norm_num [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, quotientSample, quotientSample, hx, hx2, E, DefinedWithPowers,
      evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat]
  · norm_num [rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule107XPowerTimesBinomialPowerSubstitution, quotientSample, quotientSample, E, quotientDenominatorWitness,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedWithPowers,
      evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update,
      FieldInterpretation.complex, Complex.one_cpow, Complex.cpow_neg_one, Complex.mem_slitPlane_iff,
      Expr.closed, intValue?_eq_some_iff]

/-- Keep the quotient rule's written order tests, including the actual denominator. -/
def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten : CalculusRule :=
  { rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution with
    id := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.id ++ "AsWritten"
    conditions := rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.conditions.take 4 ++
      [.gt (.var "p") (.int (-1)), .gt (.int 0) (.var "p")] }

noncomputable def rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.heads : List HeadSemantics :=
  rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads

/-- At `x=1` and `p=-1/2` the source is regular but the residual divides
by zero: the written quotient is `1` and all binomial slopes are `1`. -/
theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten_not_holds_real :
    ¬ rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.heads .real := by
  intro h
  let E := quotientDenominatorWitness ℝ
  have ha : E.Admits HeadSemantics.real rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.heads := by
    intro k hk meaning hm
    simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.heads, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads] at hk
    subst k
    simp [Heads.denominator] at hm
    subst meaning
    simp [E, quotientDenominatorWitness, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList,
      Heads.denominator, lookupMeaning, Heads.unaryRationalHeadMeaning]
  have hs := h.2 E ha
  change SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
    "x" rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.conditions rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.body rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.result rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.integrals rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.substs at hs
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined pairSample (1 : ℝ) ?_ ?_ ?_ hs
  · intro c hk
    simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (witness_rational_reading (P := PowerExtension.realWithHeads E) rfl pairSample
        (by norm_num [pairSample, quotientSample]))
    · exact ⟨trivial, -1 / 2, by norm_num [evalWithPowers, pairSample, quotientSample]⟩
    all_goals
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, pairSample, quotientSample,
        E, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, Expr.closed, Complex.cpow_neg_one, Real.rpow_neg_one]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    have hx2 : 0 < x ^ 2 := by positivity
    real_defined [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, pairSample, quotientSample, hx, hx2, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_two]
  · real_defined [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, pairSample, quotientSample, E, quotientDenominatorWitness,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Real.one_rpow, Real.rpow_neg_one, DefinedArgumentsWithPowers, evalArgumentsWithPowers]

/-- At `x=1` and `p=-1/2` the source is regular but the residual divides
by zero: the written quotient is `1` and all binomial slopes are `1`. -/
theorem rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten_not_holds_complex :
    ¬ rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.heads .complex := by
  intro h
  let E := quotientDenominatorWitness ℂ
  have ha : E.Admits HeadSemantics.complex rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.heads := by
    intro k hk meaning hm
    simp [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten.heads, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution.heads] at hk
    subst k
    simp [Heads.denominator] at hm
    subst meaning
    simp [E, quotientDenominatorWitness, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList,
      Heads.denominator, lookupMeaning, Heads.unaryRationalHeadMeaning]
  refine new_integrand_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl ha rfl pairSample ?_ (1 : ℂ) ?_ ?_ ?_
  · constants_off_cuts [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, pairSample, quotientSample, E,
      quotientDenominatorWitness, Complex.mem_slitPlane_iff]
  · intro c hk
    simp only [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inr (witness_rational_reading (P := PowerExtension.complexWithHeads E) rfl pairSample
        (by norm_num [pairSample, quotientSample]))
    · exact ⟨trivial, -1 / 2, by norm_num [evalWithPowers, pairSample, quotientSample]⟩
    all_goals
      norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, pairSample, quotientSample,
        E, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
        intValue?_eq_some_iff, Expr.closed, Complex.cpow_neg_one, Real.rpow_neg_one]
  · have h1 : ∀ᶠ z : ℂ in 𝓝 1, z ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])
    have h2 : ∀ᶠ z : ℂ in 𝓝 1, z ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun z : ℂ => z ^ 2) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [h1, h2] with x hx hx2
    norm_num [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, pairSample, quotientSample, hx, hx2, E, DefinedWithPowers,
      evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat]
  · norm_num [rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitutionAsWritten, rubi01_01_03_02UnreleasedRule108XPowerTimesTwoBinomialPowersSubstitution, pairSample, quotientSample, E, quotientDenominatorWitness,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, DefinedWithPowers,
      evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update,
      FieldInterpretation.complex, Complex.one_cpow, Complex.cpow_neg_one, Complex.mem_slitPlane_iff,
      Expr.closed, intValue?_eq_some_iff]

/-- The release has only the integer shifted-order selector. -/
def rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten : CalculusRule :=
  { rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution with
    id := rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.id ++ "AsWritten"
    conditions := rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution.conditions.take 1 }

/-- At `a=0`, `b=m=n=p=1`, and `x=1`, the source is regular but the
substitution is `y=1` and the written residual contains `(1-y)⁻⁴`. -/
theorem rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten_not_holds_real :
    ¬ rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.HoldsForAllExponents .real := by
  intro h
  let A : String → ℝ := fun s => if s = "a" then 0 else 1
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real
    "x" rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.conditions rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.body rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.result rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.integrals rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.substs at h
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined A (1 : ℝ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
    subst c
    real_defined [A]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
    real_defined [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution, A, hx]
  · real_defined [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution, A, Real.one_rpow, Real.rpow_neg_one]


/-- Even with nonzero intercept, an odd coordinate power can send a regular
real source to a negative quotient. With `m=1`, `n=3`, `p=1/3`, `a=2`, `b=1`
and `x=-1`, the residual needs `(-1)^(-1/3)`. -/
theorem rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten_not_holds_real_at_negative_quotient :
    ¬ rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.HoldsForAllExponents .real := by
  intro h
  let A : String → ℝ := fun s => if s = "a" then 2 else if s = "n" then 3
    else if s = "p" then 1 / 3 else 1
  change SubstitutionHoldsForAllExponents FieldInterpretation.real PowerExtension.real
    "x" rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.conditions rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.body rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.result rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.integrals rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten.substs at h
  have hP (z : ℝ) : PowerExtension.real.pow z 3 = z ^ 3 := Real.rpow_natCast z 3
  have forget_sign (k : ℤ) : (-1 / 3 : ℝ) ≠ k := by
    intro hk
    have h1 : (-1 : ℝ) < k := by linarith
    have h2 : (k : ℝ) < 0 := by linarith
    exact (by omega : ¬(-1 < k ∧ k < 0)) ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine not_substitutionHoldsForAllExponents_of_new_integrand_undefined A (-1 : ℝ) ?_ ?_ ?_ h
  · intro c hc
    simp only [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution, List.take_succ_cons, List.take_zero, List.mem_singleton] at hc
    subst c
    real_defined [A]
  · have hB : ∀ᶠ z : ℝ in 𝓝 (-1), 0 < 2 + z ^ 3 :=
      (show ContinuousAt (fun z : ℝ => 2 + z ^ 3) (-1) by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hB, gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with z hz hneg
    have h0 := ne_of_lt hneg
    real_defined [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution, A, hP, hz, h0, hneg.not_gt,
      show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩,
      show ∃ k : ℤ, (3 : ℝ) = k from ⟨3, by norm_num⟩]
  · real_defined [rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitutionAsWritten, rubi01_01_03_02Rule097XPowerTimesBinomialPowerSubstitution, A, hP]
    simpa only [neg_div] using forget_sign

end OSR.Rubi
