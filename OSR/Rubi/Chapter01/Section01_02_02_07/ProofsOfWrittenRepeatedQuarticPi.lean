module

public import OSR.Rubi.Chapter01.Section01_02_02_07.ProofsForQuarticEllipticRationalWeight
public import OSR.Toolkit.VariantCoverage
import OSR.ComplexArctan
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPi
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.PrincipalConstantRootFromWrittenSource
import OSR.Toolkit.ReciprocalSubstitution

@[expose] public section

/-! # The literal elliptic-Pi formula across a repeated quartic root

The repeated quartic has a regular source on the far side of the root. The
printed amplitude still integrates through the singular point `π/2` for
elliptic parameter one. The rational-weight correction does not transport
an elliptic primitive through that pole.
-/

namespace OSR.Rubi.WrittenRepeatedQuarticPi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Set Topology
open OSR.FractionalPower.RealCounterexample

abbrev parent (hyperbolic : Bool) := if hyperbolic then
  rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm
  else rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm

noncomputable abbrev heads := [Heads.ellipticPi]
abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev neg := Expr.app1 .neg
abbrev sq (F : Expr) := Expr.pow F (z 2)
abbrev inv (F : Expr) := Expr.pow F (z (-1))
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev firstCoefficient := v "A"
abbrev secondCoefficient := v "B"
abbrev normRad := add (add (neg b) (mul (mul c d) (inv e))) (mul (mul a e) (inv d))
abbrev signTest (hyperbolic : Bool) := if hyperbolic then Condition.gt (z 0) normRad else .gt normRad (z 0)
abbrev writtenTests (hyperbolic : Bool) :=
  [Condition.ne (add (mul c (sq d)) (mul (mul (z (-1)) a) (sq e))) (z 0),
    .gt (mul c (inv a)) (z 0), .eq (add (mul c (sq firstCoefficient)) (mul (mul (z (-1)) a) (sq secondCoefficient))) (z 0),
    .gt (mul secondCoefficient (inv firstCoefficient)) (z 0), signTest hyperbolic]

/-- The identical body and result on the exact written sign tests. -/
def writtenSelectors (r : CalculusRule) (hyperbolic : Bool) : CalculusRule := { r with
  id := r.id ++ "AsPrinted"
  conditions := writtenTests hyperbolic
  offCutComplex := [] }

abbrev previous :=
  rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision

abbrev asPrinted (hyperbolic : Bool) := writtenSelectors (parent hyperbolic) hyperbolic

/-- Specialize the rational-weight division to the exact release parent. -/
def rationalWeight (hyperbolic : Bool) : CalculusRule := { parent hyperbolic with
  id := (parent hyperbolic).id ++ "ByRationalWeightDivision"
  shape := .antiderivRec
  conditions := previous.conditions
  result := previous.result
  integrals := previous.integrals
  offCutComplex := [] }

theorem rationalWeight_holds_real (hyperbolic : Bool) : (rationalWeight hyperbolic).HoldsForAllExponents .real := by
  cases hyperbolic <;> exact
    rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_real

theorem rationalWeight_holds_complex (hyperbolic : Bool) : (rationalWeight hyperbolic).HoldsForAllExponents .complex := by
  cases hyperbolic <;> exact
    rubi01_02_02_07UnreleasedRule031QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_complex

abbrev scale {K : Type} [Ring K] (hyperbolic : Bool) : K := if hyperbolic then -2 else 2
abbrev sample {K : Type} [Ring K] (hyperbolic : Bool) (name : String) : K :=
  if name = "b" then -2 else if name = "e" then scale hyperbolic else 1
private noncomputable abbrev phi : ℝ := 2 * Real.arctan 2

private theorem phi_gt : Real.pi / 2 < phi := by
  have h := Real.arctan_strictMono (show (1 : ℝ) < 2 by norm_num)
  rw [Real.arctan_one] at h
  dsimp [phi]
  linarith

private theorem pi_not_defined_real (n : ℝ) : ¬ Heads.RealEllipticPiDomain n phi 1 := by
  intro h
  let t : ℝ := (Real.pi / 2) / phi
  have hp : 0 < phi := lt_trans (by positivity) phi_gt
  have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨div_nonneg (by positivity) hp.le, (div_le_iff₀ hp).2 (by simpa using phi_gt.le)⟩
  have hprod : t * phi = Real.pi / 2 := div_mul_cancel₀ _ hp.ne'
  have hh := h.1 t ht
  rw [hprod, Real.sin_pi_div_two] at hh
  norm_num at hh

private theorem pi_not_defined_complex (n : ℂ) : ¬ Heads.ComplexEllipticPiDomain n (phi : ℂ) 1 := by
  intro h
  have hp := h.2.2 (.inr (.inl rfl))
  rw [Complex.ofReal_re, abs_of_pos (lt_trans (by positivity) phi_gt)] at hp
  exact (not_lt_of_ge phi_gt.le) hp

private theorem real_source_near (hyperbolic : Bool) :
    ∀ᶠ t : ℝ in 𝓝 2, (1+scale hyperbolic*t^2 ≠ 0) ∧ 0 < 1+ -(2*t^2)+t^4 := by
  have hD : ContinuousAt (fun t : ℝ => 1+scale hyperbolic*t^2) 2 := by fun_prop
  have hQ : ContinuousAt (fun t : ℝ => 1+ -(2*t^2)+t^4) 2 := by fun_prop
  have hd : (1+scale hyperbolic*(2 : ℝ)^2) ≠ 0 := by cases hyperbolic <;> norm_num
  filter_upwards [hD.eventually (isOpen_ne.mem_nhds hd), hQ.eventually (lt_mem_nhds (show (0 : ℝ) < 1+ -(2*2^2)+2^4 by norm_num))] with t hd hq
  exact ⟨hd, hq⟩

private theorem complex_source_near (hyperbolic : Bool) :
    ∀ᶠ t : ℂ in 𝓝 2, (1+scale hyperbolic*t^2 ≠ 0) ∧ 1+ -(2*t^2)+t^4 ∈ Complex.slitPlane := by
  have hD : ContinuousAt (fun t : ℂ => 1+scale hyperbolic*t^2) 2 := by fun_prop
  have hQ : ContinuousAt (fun t : ℂ => 1+ -(2*t^2)+t^4) 2 := by fun_prop
  have hd : (1+scale hyperbolic*(2 : ℂ)^2) ≠ 0 := by cases hyperbolic <;> norm_num
  filter_upwards [hD.eventually (isOpen_ne.mem_nhds hd),
    hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num)))] with t hd hq
  exact ⟨hd, hq⟩

local macro "read_sample_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, parent, asPrinted, writtenSelectors, writtenTests, signTest, normRad, sample, scale,
    v, z, a, b, c, d, e, firstCoefficient, secondCoefficient, add, mul, sq, inv, CoverageReading.real,
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm,
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, evalArgumentsWithPowers] $[$loc]?)

local macro "read_sample_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, parent, asPrinted, writtenSelectors, writtenTests, signTest, normRad, sample, scale,
    v, z, a, b, c, d, e, firstCoefficient, secondCoefficient, add, mul, sq, inv, CoverageReading.complex,
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm,
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm,
    HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PrincipalDomain.complex, PowerExtension.complexWithHeads, Complex.cpow_natCast, Complex.cpow_ofNat,
    Complex.cpow_neg_one, complex_sqrt_one, Expr.closed, Expr.variesWith,
    Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Function.update,
    intValue?_eq_some_iff] $[$loc]?)

private theorem real_source (E : HeadInterpretation ℝ) (hyperbolic : Bool) :
    (CoverageReading.real E).SourceAt (asPrinted hyperbolic) (sample hyperbolic) 2 := by
  constructor
  · intro test ht
    cases hyperbolic <;> simp [asPrinted, writtenSelectors, writtenTests] at ht <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      change ConditionHoldsWithPowers _ _ _ _ <;> read_sample_real [sample]
  · filter_upwards [real_source_near hyperbolic] with t ⟨hd, hq⟩
    cases hyperbolic <;> simp [scale] at hd <;>
      read_sample_real [hd, hq, hq.le, real_root_ne_zero hq]

private theorem complex_source (E : HeadInterpretation ℂ) (hyperbolic : Bool) :
    (CoverageReading.complex E).SourceAt (asPrinted hyperbolic) (sample hyperbolic) 2 := by
  constructor
  · intro test ht
    cases hyperbolic <;> simp [asPrinted, writtenSelectors, writtenTests] at ht <;>
      rcases ht with rfl | rfl | rfl | rfl | rfl <;>
      change ConditionHoldsWithPrincipalValues _ _ .complex _ _ <;> read_sample_complex [sample]
  · filter_upwards [complex_source_near hyperbolic] with t ⟨hd, hq⟩
    have hr := complex_sqrt_ne_zero hq
    cases hyperbolic <;> simp [scale] at hd <;> read_sample_complex [hd, hq, hr]

/-- The amplitude in the printed result crosses the m=1 pole even though
the source is regular in a neighborhood of x=2. -/
theorem asPrinted_not_holds_real (hyperbolic : Bool) :
    ¬ (asPrinted hyperbolic).HoldsForAllExponentsWithHeads heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hPi := fun n φ m => (ReadsPi.real hE n φ m).2
  have hw := h.2 E hE
  have hs := real_source E hyperbolic
  cases hyperbolic <;>
    have hR := (hw _ hs.1 2 hs.2).1.self_of_nhds <;>
    have hp := hR.2.2.2 <;>
    read_sample_real [hPi, phi] at hp <;>
    have hp' := (hPi _ _ _).1 hp <;>
    change Heads.RealEllipticPiDomain _ (2 * Real.arctan (Real.sqrt 1 * 2))
      (1 / 2 + 2 * (4 * Real.sqrt 1 ^ 2) ^ (-1 : ℝ)) at hp' <;>
    norm_num [phi, Real.sqrt_one, Real.rpow_neg_one] at hp' <;>
    exact pi_not_defined_real _ hp'

theorem asPrinted_not_holds_complex (hyperbolic : Bool) :
    ¬ (asPrinted hyperbolic).HoldsForAllExponentsWithHeads heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hPi := fun n φ m => (ReadsPi.complex hE n φ m).2
  have hw := (h.2 E hE).2.2
  have hs := complex_source E hyperbolic
  have hpOfReal : (2 : ℂ) * ComplexFunctions.arctan 2 = (phi : ℂ) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← ComplexFunctions.ofReal_arctan]
    push_cast
    rfl
  cases hyperbolic <;>
    have hR := (hw _ hs.1 2 hs.2).1.self_of_nhds <;>
    have hp := hR.2.2.2 <;>
    read_sample_complex [hPi] at hp <;>
    change Heads.ComplexEllipticPiDomain _ (2 * ComplexFunctions.arctan 2) 1 at hp <;>
    rw [hpOfReal] at hp <;>
    exact pi_not_defined_complex _ hp

private theorem preserves_source (hyperbolic : Bool) :
    ∀ r ∈ [rationalWeight hyperbolic], r.x = (asPrinted hyperbolic).x ∧
      r.body = (asPrinted hyperbolic).body ∧ r.independent = (asPrinted hyperbolic).independent := by
  intro r hr
  rw [List.mem_singleton.mp hr]
  exact ⟨rfl, rfl, rfl⟩

private theorem written_scale_mem (hyperbolic : Bool) : signTest hyperbolic ∈ (asPrinted hyperbolic).conditions := by
  simp [asPrinted, writtenSelectors, writtenTests]

private theorem written_slope_real (E : HeadInterpretation ℝ) (hyperbolic : Bool) (env : String → ℝ)
    (h : (CoverageReading.real E).condition env (signTest hyperbolic)) : env "e" ≠ 0 := by
  have hav : DefinedWithPowers _ (PowerExtension.realWithHeads E) env normRad := by
    cases hyperbolic
    · exact h.1
    · exact h.2.1
  exact (PowerDerivativeLaws.realWithHeads E).ne_zero_of_pow_neg_one hav.1.2.2

private theorem written_slope_complex (E : HeadInterpretation ℂ) (hyperbolic : Bool) (env : String → ℂ)
    (h : (CoverageReading.complex E).condition env (signTest hyperbolic)) : env "e" ≠ 0 := by
  have hav : PrincipalValue E [] env normRad := by
    cases hyperbolic
    · exact h.1
    · exact h.2.1
  exact principal_inverse_base_ne E hav.1.2.2

/-- Although the written sign selector admits m=1, it already requires
`e ≠ 0` because the compared radicand contains the literal `1/e`. Thus the
single rational-weight division covers the entire written real source. -/
theorem covered_real (hyperbolic : Bool) :
    (asPrinted hyperbolic).CoveredByVariants heads [rationalWeight hyperbolic] .real := by
  refine ⟨by simp, preserves_source hyperbolic, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticPi_allHeadsHaveMeaning_real
    exact ⟨E, sample hyperbolic, 2, hE, real_source E hyperbolic⟩
  · intro E _ env t ht
    refine ⟨rationalWeight hyperbolic, by simp, ?_, ?_⟩
    · intro s hs
      change s ∈ [.ne e (z 0)] at hs
      rw [List.mem_singleton.mp hs]
      refine ⟨trivial, trivial, ?_⟩
      simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using
        written_slope_real E hyperbolic env (ht.1 _ (written_scale_mem hyperbolic))
    · cases hyperbolic <;> exact ht.2

/-- The complex case uses the same source domain and radical branch. -/
theorem covered_complex (hyperbolic : Bool) :
    (asPrinted hyperbolic).CoveredByVariants heads [rationalWeight hyperbolic] .complex := by
  refine ⟨by simp, preserves_source hyperbolic, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ ellipticPi_allHeadsHaveMeaning_complex
    exact ⟨E, sample hyperbolic, 2, hE, complex_source E hyperbolic⟩
  · intro E _ env t ht
    refine ⟨rationalWeight hyperbolic, by simp, ?_, ?_⟩
    · intro s hs
      change s ∈ [.ne e (z 0)] at hs
      rw [List.mem_singleton.mp hs]
      refine ⟨trivial, trivial, ?_⟩
      simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using
        written_slope_complex E hyperbolic env (ht.1 _ (written_scale_mem hyperbolic))
    · cases hyperbolic <;> exact ht.2

end OSR.Rubi.WrittenRepeatedQuarticPi

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower WrittenRepeatedQuarticPi

/-- The written release selectors and unchanged outer elliptic formula. -/
def rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { writtenSelectors rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm false with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:13"
    conditions := writtenTests false }

noncomputable def rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads : List OSR.HeadSemantics := [Heads.ellipticPi]

/-- A rational-weight reduction preserving the radical, independent of the Pi chart. -/
def rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision : CalculusRule := { rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm with
    id := "integration.rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:13"
    shape := .antiderivRec
    conditions := [.ne e (z 0)]
    result := previous.result
    integrals := previous.integrals
    offCutComplex := [] }

/-- At `x = 2` the source is regular, but the printed elliptic Pi has parameter one and its integration path crosses a pole. -/
theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads .real :=
  asPrinted_not_holds_real false

theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_real :
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.HoldsForAllExponents .real := rationalWeight_holds_real false

theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_covered_by_variants_real :
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.CoveredByVariants rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads [rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision] .real :=
  covered_real false

/-- At `x = 2` the source is regular, but the printed elliptic Pi has parameter one and its integration path crosses a pole. -/
theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads .complex :=
  asPrinted_not_holds_complex false

theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_complex :
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.HoldsForAllExponents .complex := rationalWeight_holds_complex false

theorem rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_covered_by_variants_complex :
    rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.CoveredByVariants rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads [rubi01_02_02_07Rule013QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision] .complex :=
  covered_complex false

/-- The written release selectors and unchanged outer elliptic formula. -/
def rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted : CalculusRule :=
  { writtenSelectors rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm true with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:15"
    conditions := writtenTests true }

noncomputable def rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads : List OSR.HeadSemantics := [Heads.ellipticPi]

/-- A rational-weight reduction preserving the radical, independent of the Pi chart. -/
def rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision : CalculusRule := { rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedForm with
    id := "integration.rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.7 P(x) (d+e x^2)^q (a+b x^2+c x^4)^p.m:15"
    shape := .antiderivRec
    conditions := [.ne e (z 0)]
    result := previous.result
    integrals := previous.integrals
    offCutComplex := [] }

/-- At `x = 2` the source is regular, but the printed elliptic Pi has parameter one and its integration path crosses a pole. -/
theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads .real :=
  asPrinted_not_holds_real true

theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_real :
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.HoldsForAllExponents .real := rationalWeight_holds_real true

theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_covered_by_variants_real :
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.CoveredByVariants rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision] .real :=
  covered_real true

/-- At `x = 2` the source is regular, but the printed elliptic Pi has parameter one and its integration path crosses a pole. -/
theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads .complex :=
  asPrinted_not_holds_complex true

theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision_holds_complex :
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision.HoldsForAllExponents .complex := rationalWeight_holds_complex true

theorem rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted_covered_by_variants_complex :
    rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.CoveredByVariants rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormAsPrinted.heads [rubi01_02_02_07Rule015QuadraticBinomialOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialClosedFormByRationalWeightDivision] .complex :=
  covered_complex true

end OSR.Rubi
