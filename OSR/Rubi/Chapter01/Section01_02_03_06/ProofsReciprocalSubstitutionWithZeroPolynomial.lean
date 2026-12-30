module

public import OSR.Rubi.Chapter01.Section01_02_03_06.ProofsReciprocalPolynomial
public import OSR.Rubi.Chapter01.Section01_02_03_06.StatedRules001To022AndUnreleasedRule022AndVersion4_16Rules011To019
public import OSR.Toolkit.PolynomialDegreeAtZero
public import OSR.Toolkit.VariantCoverage

@[expose] public section

/-! # The zero polynomial in two written reciprocal substitutions -/

namespace OSR.Rubi.ReciprocalSubstitutionWithZeroPolynomial
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.PolynomialDegreeAtZero
open Filter Topology

abbrev parent (weighted : Bool) := if weighted then
  rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution
  else rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitution

abbrev v := Expr.var
abbrev z := Expr.int
abbrev times := Expr.app2 .mul
abbrev plus := Expr.app2 .add
abbrev polyTest := Condition.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [weight "Pq" "x"]) (.args [])
abbrev disc := plus (.pow (v "b") (z 2)) (times (times (times (z (-1)) (z 4)) (v "a")) (v "c"))
abbrev writtenTests (weighted : Bool) := [polyTest, .eq (v "n2") (times (z 2) (v "n")),
  .ne disc (z 0), .int (v "n"), .gt (z 0) (v "n"), if weighted then .nrat (v "m") else .int (v "m")]

def asPrinted (weighted : Bool) : CalculusRule := { parent weighted with
  id := (parent weighted).id ++ "AsPrinted"
  conditions := writtenTests weighted
  offCutComplex := [] }

noncomputable abbrev originalHeads := [Heads.isPolynomial, Heads.polynomialDegree]
private abbrev zeroFns {K : Type} [Zero K] (E : HeadInterpretation K) : HeadInterpretation K :=
  { E with fn := fun _ _ => 0, fnDefined := fun _ _ => True }

private theorem zeroFns_admit {K : Type} [Zero K] {E : HeadInterpretation K}
    {sel : HeadSemantics → Option (HeadMeaning K)} {hs : List HeadSemantics}
    (hE : E.Admits sel hs) : (zeroFns E).Admits sel hs := by
  intro p hp m hm
  cases m <;> exact hE p hp _ hm

private noncomputable abbrev complexField (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation (zeroFns E)
private noncomputable abbrev complexPower (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads (zeroFns E)
private abbrev C (E : HeadInterpretation ℂ) := (CoverageReading.complex (zeroFns E)).condition
private abbrev D (E : HeadInterpretation ℂ) (r : CalculusRule) := (CoverageReading.complex (zeroFns E)).defined r
private abbrev zeroPartial : PartialFunction ℂ := ⟨fun _ => 0, fun _ => True⟩

private theorem sample_poly (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex originalHeads)
    (env : String → ℂ) : C E env polyTest := by
  have hQ := hE Heads.isPolynomial (by simp [originalHeads]) Heads.isPolynomialMeaning rfl
  refine ⟨trivial, ⟨⟨0, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩, ?_⟩
  have hP : E.pred Heads.isPolynomial.sym [zeroPartial] [] := (hQ _ _).2 ⟨0, fun _ => ⟨trivial, by simp [zeroPartial]⟩⟩
  simpa [evalBodiesOffCuts, weight, evalWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalArgumentsWithPowers, zeroFns, FieldInterpretation.withHeadInterpretation, zeroPartial, Heads.isPolynomial] using hP

private theorem sample_no_degree (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex originalHeads)
    (r : CalculusRule) (env : String → ℂ) : ¬ D E r env (degree "Pq" "x") := by
  have hX := hE Heads.polynomialDegree (by simp [originalHeads]) Heads.polynomialDegreeMeaning rfl
  intro hd
  have hb : E.bindDefined Heads.polynomialDegree.sym [zeroPartial] [] := by
    simpa [degree, weight, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArgumentsWithPowers,
      zeroFns, FieldInterpretation.withHeadInterpretation, zeroPartial, Heads.polynomialDegree] using hd.2.2
  have hn := ((hX.2 _ _).1 hb).2
  exact hn (Heads.polynomialOfFunction_eq (p := 0) fun _ => by simp [zeroPartial])

private noncomputable abbrev sample (weighted : Bool) (name : String) : ℂ :=
  if name = "n" then -1 else if name = "n2" then -2 else if name = "b" then 0
  else if name = "m" then (if weighted then Complex.I else 1) else 1

private theorem sample_I_nrat : ¬ ∃ q : ℚ, Complex.I = (q : ℂ) := by
  rintro ⟨q, hq⟩
  have hh := congrArg Complex.im hq
  simp at hh

local macro "sample_calculation" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, parent, asPrinted, writtenTests, times, plus, v, z, disc, sample, zeroFns,
    rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitution,
    rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitution,
    C, D, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PrincipalDomain.complex, Expr.closed, Expr.variesWith, Expr.varList, PowerExtension.complexWithHeads,
    Complex.cpow_intCast, Complex.cpow_ofNat, Complex.cpow_neg_one, intValue?_eq_some_iff,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Function.update, sample_I_nrat] $[$loc]?)

private theorem sample_conditions (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex originalHeads)
    (weighted : Bool) : ∀ s ∈ (asPrinted weighted).conditions, C E (sample weighted) s := by
  have hp := sample_poly E hE (sample weighted)
  cases weighted <;> intro c hc <;>
    simp only [asPrinted, writtenTests, Bool.false_eq_true, if_false, if_true, List.mem_cons,
      List.not_mem_nil, or_false] at hc <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hp | sample_calculation [hp]

private theorem sample_body (E : HeadInterpretation ℂ) (weighted : Bool) :
    ∀ᶠ u : ℂ in 𝓝 1, D E (asPrinted weighted) (Function.update (sample weighted) "x" u) (asPrinted weighted).body := by
  have hu : ∀ᶠ u : ℂ in 𝓝 1, u ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds Complex.one_mem_slitPlane
  have hq : ∀ᶠ u : ℂ in 𝓝 1, 1+u^(-2 : ℤ) ∈ Complex.slitPlane :=
    (show ContinuousAt (fun u : ℂ => 1+u^(-2 : ℤ)) 1 by fun_prop (disch := norm_num)).eventually
      (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))
  filter_upwards [hu, hq] with u hu hq
  cases weighted <;> sample_calculation [hu, hq, Complex.slitPlane_ne_zero hu, Complex.slitPlane_ne_zero hq] <;> left <;> simpa only [show (-2 : ℂ) = ((-2 : ℤ) : ℂ) by norm_num, Complex.cpow_intCast] using hq

/-- Both written residuals read `Expon[Pq,x]` on the zero polynomial. It
fails at the mapped interior point, not at the pole of the reciprocal. -/
theorem written_not_holds_complex (weighted : Bool) :
    ¬ (asPrinted weighted).HoldsForAllExponentsWithHeads originalHeads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hw := (h.2 (zeroFns E) (zeroFns_admit hE)).2.2
  have hR : (asPrinted weighted).HoldsOnDomain (complexField E) (complexPower E) (D E (asPrinted weighted)) (C E) (asPrinted weighted).body := by
    cases weighted <;> exact hw
  cases weighted with
  | false =>
      have hG := (hR (sample false) (sample_conditions E hE false) 1 (sample_body E false)).1
      let i := (parent false).integrals[0]'(by decide)
      have hi : i ∈ (asPrinted false).integrals := List.mem_cons_self
      have hg := (hG i hi).2.self_of_nhds
      exact sample_no_degree E hE _ _ hg.1.1.1.2.1
  | true =>
      have hG := (hR (sample true) (sample_conditions E hE true) 1 (sample_body E true)).1
      let i := (parent true).integrals[0]'(by decide)
      have hi : i ∈ (asPrinted true).integrals := List.mem_cons_self
      have hg := (hG i hi).2.self_of_nhds
      exact sample_no_degree E hE _ _ hg.1.1.1.2.1

private noncomputable abbrev realSample (name : String) : ℝ :=
  if name = "n" then -1 else if name = "n2" then -2 else if name = "b" then 0 else 1
private noncomputable abbrev realField (E : HeadInterpretation ℝ) := FieldInterpretation.real.withHeadInterpretation (zeroFns E)
private noncomputable abbrev realPower (E : HeadInterpretation ℝ) := PowerExtension.realWithHeads (zeroFns E)
private abbrev Cr (E : HeadInterpretation ℝ) := ConditionHoldsWithPowers (realField E) (realPower E)
private abbrev Dr (E : HeadInterpretation ℝ) := DefinedWithPowers (realField E) (realPower E)

local macro "real_sample" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, parent, asPrinted, writtenTests, times, plus, v, z, disc, realSample, zeroFns,
    rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Expr.closed, PowerExtension.realWithHeads, Real.rpow_intCast, Real.rpow_natCast,
    intValue?_eq_some_iff, Function.update] $[$loc]?)

private theorem sample_real_source (E : HeadInterpretation ℝ) (hE : E.Admits HeadSemantics.real originalHeads) :
    (CoverageReading.real (zeroFns E)).SourceAt (asPrinted false) realSample 1 := by
  have hQ := hE Heads.isPolynomial (by simp [originalHeads]) Heads.isPolynomialMeaning rfl
  have hp : Cr E realSample polyTest := by
    refine ⟨trivial, ⟨⟨0, ⟨⟨trivial, trivial⟩, trivial⟩⟩, trivial⟩, ?_⟩
    let f : PartialFunction ℝ := ⟨fun _ => 0, fun _ => True⟩
    have hP : E.pred Heads.isPolynomial.sym [f] [] := (hQ _ _).2 ⟨0, fun _ => ⟨trivial, by simp [f]⟩⟩
    simpa [evalBodiesAsFunctionsWithPowers, weight, evalWithPowers, DefinedWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, zeroFns, FieldInterpretation.withHeadInterpretation, f, Heads.isPolynomial] using hP
  have hc : ∀ s ∈ (asPrinted false).conditions, Cr E realSample s := by real_sample [hp]
  have hF : ∀ᶠ u : ℝ in 𝓝 1, Dr E (Function.update realSample "x" u) (asPrinted false).body := by
    have hpos : ∀ᶠ u : ℝ in 𝓝 1, 0 < u := Ioi_mem_nhds zero_lt_one
    filter_upwards [hpos] with u hu
    have hq : 0 < 1+u^(-2 : ℤ) := by positivity
    real_sample [hu, hq, show 0 < 1 + (u ^ 2)⁻¹ by positivity]
  exact ⟨hc, hF⟩

/-- The written reciprocal source is inhabited over ℝ; no degree is
required to check the written tests or the local source premise. -/
theorem inhabited_real : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
    E.Admits HeadSemantics.real originalHeads ∧ (CoverageReading.real E).SourceAt (asPrinted false) env t := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real originalHeads
    (by simp [AllHeadsHaveMeaning, originalHeads, Heads.isPolynomial, Heads.polynomialDegree])
  exact ⟨zeroFns E, realSample, 1, zeroFns_admit hE, sample_real_source E hE⟩

/-- The two complex witnesses make their respective written sources
inhabited independently of the invalid printed residuals. -/
theorem inhabited_complex (weighted : Bool) : ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ),
    E.Admits HeadSemantics.complex originalHeads ∧ (CoverageReading.complex E).SourceAt (asPrinted weighted) env t := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex originalHeads
    (by simp [AllHeadsHaveMeaning, originalHeads, Heads.isPolynomial, Heads.polynomialDegree])
  refine ⟨zeroFns E, sample weighted, 1, zeroFns_admit hE,
    sample_conditions E hE weighted, ?_⟩
  cases weighted <;> exact sample_body E _

/-- The same degree obstruction survives over ℝ, where the source is regular
on the positive half-line near the sample. -/
theorem written_not_holds_real :
    ¬ (asPrinted false).HoldsForAllExponentsWithHeads originalHeads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hP : (asPrinted false).HoldsForIntegrandWithPowers (realField E) (realPower E) (asPrinted false).body :=
    h.2 (zeroFns E) (zeroFns_admit hE)
  have hR := holdsForIntegrandWithPowers_iff.mp hP
  obtain ⟨hc, hF⟩ := sample_real_source E hE
  let i := (parent false).integrals[0]'(by decide)
  have hi : i ∈ (asPrinted false).integrals := List.mem_cons_self
  have hg := (((hR realSample hc 1 hF).1 i hi).2.self_of_nhds).1.1.1.2.1
  have hX := hE Heads.polynomialDegree (by simp [originalHeads]) Heads.polynomialDegreeMeaning rfl
  let f : PartialFunction ℝ := ⟨fun _ => 0, fun _ => True⟩
  have hb : E.bindDefined Heads.polynomialDegree.sym [f] [] := by
    simpa [evalBodiesAsFunctions, weight, eval, Defined, DefinedArguments, evalArgumentsWithPowers,
      zeroFns, FieldInterpretation.withHeadInterpretation, Heads.polynomialDegree, f] using hg.2.2
  exact ((hX.2 _ _).1 hb).2 (Heads.polynomialOfFunction_eq (p := 0) fun _ => by simp [f])

end OSR.Rubi.ReciprocalSubstitutionWithZeroPolynomial

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit.PolynomialDegreeAtZero Filter Topology
open ReciprocalSubstitutionWithZeroPolynomial

/-- The literal selectors and substitution of release §1.2.3.6 #15. -/
def rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted : CalculusRule :=
  { asPrinted false with
    conditions := writtenTests false
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:23" }

/-- The literal selectors and substitution of release §1.2.3.6 #17. -/
def rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted : CalculusRule :=
  { asPrinted true with
    conditions := writtenTests true
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.6 P(x) (d x)^m (a+b x^n+c x^(2 n))^p:25" }

noncomputable def rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.heads : List HeadSemantics := originalHeads

/-- At `x=1` take the identically zero polynomial. The written tests hold and
    the source is regular near 1, but the residual reads its undefined degree. -/
theorem rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.heads .real :=
  written_not_holds_real

/-- At `x=1` take the identically zero polynomial. The written tests hold and
    the source is regular near 1, but the residual reads its undefined degree. -/
theorem rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule015XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.heads .complex :=
  written_not_holds_complex false

noncomputable def rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.heads : List HeadSemantics := originalHeads

/-- At `x=1` take the identically zero polynomial. The written tests hold and
    the source is regular near 1, but the residual reads its undefined degree. -/
theorem rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule017XPowerTimesPolynomialTimesTrinomialPowerSubstitutionAsPrinted.heads .complex :=
  written_not_holds_complex true

end OSR.Rubi
