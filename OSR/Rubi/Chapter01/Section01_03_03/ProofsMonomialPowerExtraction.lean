module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Nonconstant
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules022To023
import Mathlib.Analysis.Complex.CauchyIntegral
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.MonomialPowerExtraction
import OSR.Toolkit.Nonconstant

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def extractionOriginal (four : Bool) : CalculusRule :=
  if four then rubi01_03_03Rule023PowerOfXPowerSumRewriting
  else rubi01_03_03Rule022PowerOfXPowerSumRewriting

private def extractionSample : String → ℂ
  | "a" => -3
  | "p" => 1 / 2
  | "s" => 2
  | "t" => 3
  | "q" => 4
  | _ => 1

private theorem extraction_sample_noninteger : ¬ ∃ k : ℤ, (1 / 2 : ℂ) = k := by
  rintro ⟨k, hk⟩
  have hr := congrArg Complex.re hk
  norm_num at hr
  have h : (2 : ℝ) * k = 1 := by linarith
  have hi : (2 : ℤ) * k = 1 := by exact_mod_cast h
  omega

private theorem extraction_sample_guards (E : HeadInterpretation ℂ) (four : Bool) :
    ∀ c ∈ (extractionOriginal four).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) extractionSample c := by
  have hi : FieldInterpretation.complex.toInt? (1 / 2) = none := by
    cases h : FieldInterpretation.complex.toInt? (1 / 2) with
    | none => rfl
    | some k => exact (extraction_sample_noninteger ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).1 h⟩).elim
  change intValue? (1 / 2 : ℂ) = none at hi
  cases four <;> simp [extractionOriginal, rubi01_03_03Rule022PowerOfXPowerSumRewriting,
    rubi01_03_03Rule023PowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, extractionSample, hi, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] <;> norm_num <;> intro k hk <;> rw [hi] at hk <;> cases hk

private def extractionSampleBase (four : Bool) (x : ℂ) : ℂ :=
  -3 * x + x ^ 2 + x ^ 3 + if four then x ^ 4 else 0

private theorem extraction_sample_body (four : Bool) :
    ∀ᶠ x : ℂ in 𝓝 (-1), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update extractionSample "x" x) (extractionOriginal four).body := by
  have hC : Continuous (extractionSampleBase four) := by
    cases four
    · change Continuous (fun x : ℂ => -3 * x + x ^ 2 + x ^ 3 + 0)
      fun_prop
    · change Continuous (fun x : ℂ => -3 * x + x ^ 2 + x ^ 3 + x ^ 4)
      fun_prop
  have hP : extractionSampleBase four (-1) ∈ Complex.slitPlane := by
    exact Or.inl (by cases four <;> norm_num [extractionSampleBase])
  filter_upwards [hC.continuousAt (Complex.isOpen_slitPlane.mem_nhds hP),
    continuousAt_id.eventually_ne (show (-1 : ℂ) ≠ 0 by norm_num)] with x hx h0
  have h₁ : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by simp⟩
  have h₂ : ∃ k : ℤ, (2 : ℂ) = k := ⟨2, by norm_num⟩
  have h₃ : ∃ k : ℤ, (3 : ℂ) = k := ⟨3, by norm_num⟩
  have h₄ : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
  cases four <;> simp [extractionOriginal, rubi01_03_03Rule022PowerOfXPowerSumRewriting,
    rubi01_03_03Rule023PowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, extractionSample,
    PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_two, intValue_complex_three,
    intValue_complex_four, h₁, h₂, h₃, h₄, extractionSampleBase] at hx ⊢ <;> simp [show x ≠ 0 from h0, hx]

private theorem extraction_sample_refutes (four : Bool) :
    ¬ (extractionOriginal four).HoldsOffAllCuts .complex := by
  cases four <;> apply not_reductionHoldsForAllExponents_of_result_not_defined extractionSample (-1)
    (extraction_sample_guards .none _) (extraction_sample_body _)
  all_goals
    intro Φ bad
    simp only [extractionOriginal, ↓reduceIte, Bool.false_eq_true,
      rubi01_03_03Rule022PowerOfXPowerSumRewriting, rubi01_03_03Rule023PowerOfXPowerSumRewriting,
      DefinedWithPowers, Expr.closed, Bool.false_eq_true, Bool.and_false, false_and, false_or] at bad
    have h := bad.1.2.1.1.2.2
    norm_num [evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.complex,
      extractionSample, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff] at h
    exact extraction_sample_noninteger h

/-- At `x=-1` the source is positive but the extracted power of `x` has exponent `1/2`. -/
theorem rubi01_03_03Rule022PowerOfXPowerSumRewriting_not_holds_complex :
    ¬ rubi01_03_03Rule022PowerOfXPowerSumRewriting.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| extraction_sample_refutes false

/-- The four-term form has the same obstruction at `x=-1`. -/
theorem rubi01_03_03Rule023PowerOfXPowerSumRewriting_not_holds_complex :
    ¬ rubi01_03_03Rule023PowerOfXPowerSumRewriting.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| extraction_sample_refutes true


section Charts

local notation "I" => FieldInterpretation.complex.withHeadInterpretation
local notation "K" => PowerExtension.complexWithHeads

def extractedSum (four : Bool) : Expr :=
  let term := fun c k => Expr.app2 .mul (.var c)
    (.pow (.var "x") (.app2 .sub (.var k) (.var "r")))
  let q := Expr.app2 .add (.app2 .add (.var "a") (term "b" "s")) (term "c" "t")
  if four then Expr.app2 .add q (term "d" "q") else q

def sourceSum (four : Bool) : Expr :=
  let term := fun c k => Expr.app2 .mul (.var c) (.pow (.var "x") (.var k))
  let q := Expr.app2 .add (.app2 .add (term "a" "r") (term "b" "s")) (term "c" "t")
  if four then Expr.app2 .add q (term "d" "q") else q

def extractionWeight : Expr := .fn "Fx" (.args [.var "x"])

def extractionBody (four : Bool) : Expr :=
  .app2 .mul (.pow (sourceSum four) (.var "p")) extractionWeight

/-- The original parameter guards, except those that treated `Fx` as a scalar. -/
def extractionConditions (four : Bool) : List Condition := (extractionOriginal four).conditions.filter fun
  | .ne (.var "Fx") (.int 0) | .or (.ne (.var "p") (.int 1)) (.ne (.var "Fx") (.int 1)) => false
  | _ => true

/-- Use the genuinely variable, everywhere-defined sample weight `1+x`. -/
def extractionWeightSample (E : HeadInterpretation ℂ) : HeadInterpretation ℂ :=
  { E with fn := fun n xs => if n = "Fx" then 1 + xs.headD 0 else E.fn n xs
           fnDefined := fun n xs => n = "Fx" ∨ E.fnDefined n xs }

def signedBase (s : ℤ) (e : Expr) : Expr := .app2 .mul (.int s) e

def extractionDen (four : Bool) (s q : ℤ) : Expr :=
  .app2 .mul (.pow (signedBase s (.var "x")) (.app2 .mul (.var "p") (.var "r")))
    (.pow (signedBase q (extractedSum four)) (.var "p"))

def extractionFactor (four : Bool) (s q : ℤ) : Expr :=
  .app2 .mul (.pow (sourceSum four) (.var "p")) (.pow (extractionDen four s q) (.int (-1)))

def extractionResidual (four : Bool) (s q : ℤ) : Expr :=
  .app2 .mul (extractionDen four s q) extractionWeight

private def extractedValue (four : Bool) (v : String → ℂ) (z : ℂ) : ℂ :=
  let q := v "a" + v "b" * z ^ (v "s" - v "r") + v "c" * z ^ (v "t" - v "r")
  if four then q + v "d" * z ^ (v "q" - v "r") else q

private def sourceValue (four : Bool) (v : String → ℂ) (z : ℂ) : ℂ :=
  let q := v "a" * z ^ v "r" + v "b" * z ^ v "s" + v "c" * z ^ v "t"
  if four then q + v "d" * z ^ v "q" else q

private def SourceExponentsDefined (four : Bool) (v : String → ℂ) (z : ℂ) : Prop :=
  PowerExtension.complex.powDefined z (v "r") ∧ PowerExtension.complex.powDefined z (v "s") ∧
    PowerExtension.complex.powDefined z (v "t") ∧ (four = true → PowerExtension.complex.powDefined z (v "q"))

private theorem extraction_source_read (E : HeadInterpretation ℂ) (four : Bool) (v : String → ℂ) (z : ℂ) :
    let ρ := Function.update v "x" z
    (DefinedWithPowers (I E) (K E) ρ (extractionBody four) ↔ (SourceExponentsDefined four v z ∧
      PowerExtension.complex.powDefined (sourceValue four v z) (v "p")) ∧ E.fnDefined "Fx" [z]) ∧
    evalWithPowers (I E) (K E) ρ (extractionBody four) = sourceValue four v z ^ v "p" * E.fn "Fx" [z] := by
  cases four <;> simp [extractionBody, extractionWeight, sourceSum, sourceValue, SourceExponentsDefined,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation] <;> tauto

private theorem extraction_sum_read (E : HeadInterpretation ℂ) (four : Bool) (v : String → ℂ) (z : ℂ)
    (h : SourceExponentsDefined four v z) :
    let ρ := Function.update v "x" z
    DefinedWithPowers (I E) (K E) ρ (extractedSum four) ∧
    evalWithPowers (I E) (K E) ρ (extractedSum four) = extractedValue four v z := by
  have hs := complex_pow_defined_sub h.1 h.2.1
  have ht := complex_pow_defined_sub h.1 h.2.2.1
  cases four
  · simp [extractedSum, extractedValue, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads]
    exact ⟨hs, ht⟩
  · have hq := complex_pow_defined_sub h.1 (h.2.2.2 rfl)
    simp [extractedSum, extractedValue, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads]
    exact ⟨⟨hs, ht⟩, hq⟩

private theorem extraction_value_factor (four : Bool) (v : String → ℂ) {z : ℂ} (hz : z ≠ 0) :
    sourceValue four v z = z ^ v "r" * extractedValue four v z := by
  cases four <;> simp only [sourceValue, extractedValue, Bool.false_eq_true, ite_true, ite_false,
    mul_add, mul_left_comm (z ^ v "r"), complex_monomial_extract_at hz] <;> ring

private theorem extraction_sum_diff (four : Bool) (v : String → ℂ) (z : ℂ)
    (h : SourceExponentsDefined four v z) : DifferentiableAt ℂ (extractedValue four v) z := by
  have D (k : ℂ) (hk : PowerExtension.complex.powDefined z k) :
      DifferentiableAt ℂ (fun x : ℂ => x ^ (k - v "r")) z :=
    (PowerDerivativeLaws.complex.deriv _ _ (complex_pow_defined_sub h.1 hk)).differentiableAt
  have d := ((D _ h.2.1).const_mul (v "b")).const_add (v "a") |>.add ((D _ h.2.2.1).const_mul (v "c"))
  cases four
  · exact d
  · exact d.add ((D _ (h.2.2.2 rfl)).const_mul (v "d"))


def extractionCut (four : Bool) (s q : ℤ) : List Expr :=
  [signedBase s (.var "x"), signedBase q (extractedSum four)]

private abbrev chartDen (four : Bool) (s q : ℤ) (v : String → ℂ) (z : ℂ) : ℂ :=
  ((s : ℂ) * z) ^ (v "p" * v "r") * ((q : ℂ) * extractedValue four v z) ^ v "p"

private theorem extraction_ext (E : HeadInterpretation ℂ) : (I E).ext = E := rfl

private theorem extraction_factor_read (E : HeadInterpretation ℂ) (four : Bool) (s q : ℤ)
    (v : String → ℂ) (z : ℂ) (hd : SourceExponentsDefined four v z)
    (hp : PowerExtension.complex.powDefined (sourceValue four v z) (v "p"))
    (hf : E.fnDefined "Fx" [z]) (hs : (s : ℂ) * z ∈ Complex.slitPlane)
    (hq : (q : ℂ) * extractedValue four v z ∈ Complex.slitPlane) :
    let ρ := Function.update v "x" z
    DefinedWithPowers (I E) (K E) ρ (extractionFactor four s q) ∧
    DefinedWithPowers (I E) (K E) ρ (extractionResidual four s q) ∧
    evalWithPowers (I E) (K E) ρ (extractionFactor four s q) =
      sourceValue four v z ^ v "p" * (chartDen four s q v z)⁻¹ ∧
    evalWithPowers (I E) (K E) ρ (extractionResidual four s q) = chartDen four s q v z * E.fn "Fx" [z] := by
  have hN : chartDen four s q v z ≠ 0 := mul_ne_zero
    (by simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hs])
    (by simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hq])
  have hQ := extraction_sum_read E four v z hd
  dsimp only at hQ
  have hD : DefinedWithPowers (I E) (K E) (Function.update v "x" z) (extractionDen four s q) ∧
      evalWithPowers (I E) (K E) (Function.update v "x" z) (extractionDen four s q) = chartDen four s q v z := by
    simp only [extractionDen, signedBase, DefinedWithPowers, evalWithPowers, hQ.1, hQ.2,
      Function.update_self, Function.update_of_ne (by decide : "p" ≠ "x"),
      Function.update_of_ne (by decide : "r" ≠ "x"), true_and, and_true, Expr.closed,
      Bool.false_and, Bool.false_eq_true, false_and, false_or]
    exact ⟨⟨.inl hs, .inl hq⟩, rfl⟩
  have hP : DefinedWithPowers (I E) (K E) (Function.update v "x" z) (.pow (sourceSum four) (.var "p")) ∧
      evalWithPowers (I E) (K E) (Function.update v "x" z) (.pow (sourceSum four) (.var "p")) = sourceValue four v z ^ v "p" := by
    have H := (extraction_source_read E four v z).1.mpr ⟨⟨hd, hp⟩, hf⟩
    constructor
    · cases four <;> exact H.1
    · cases four <;> simp [sourceSum, sourceValue, evalWithPowers, PowerExtension.complexWithHeads]
  simp only [extractionFactor, extractionResidual, extractionWeight, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, extraction_ext,
    hD.1, hD.2, Function.update_self, hf, true_and, and_true,
    Expr.closed, Bool.false_and, Bool.false_eq_true, false_and, false_or, Bool.true_eq, Int.cast_neg, Int.cast_one,
    toInt?_neg_one, Option.some.injEq]
  -- The printed inverse is an integer power at a nonzero denominator.
  have hPow : (K E).pow (chartDen four s q v z) (-1) = (chartDen four s q v z)⁻¹ := Complex.cpow_neg_one _
  simp only [DefinedWithPowers, evalWithPowers, true_and, and_true, Expr.closed,
    Bool.false_and, Bool.false_eq_true, false_and, false_or] at hP
  rw [hPow]
  exact ⟨⟨hP.1, .inl ⟨-1, rfl, fun _ => hN⟩⟩,
    by rw [hP.2]⟩


private theorem extraction_cut_read (E : HeadInterpretation ℂ) (four : Bool) (s q : ℤ)
    (v : String → ℂ) (z : ℂ)
    (h : DefinedWithPowers (I E) (K E) (Function.update v "x" z)
      (undefinedOnBranchCutsOf (extractionBody four) (extractionCut four s q))) :
    SourceExponentsDefined four v z ∧ PowerExtension.complex.powDefined (sourceValue four v z) (v "p") ∧
      E.fnDefined "Fx" [z] ∧ (s : ℂ) * z ∈ Complex.slitPlane ∧ (q : ℂ) * extractedValue four v z ∈ Complex.slitPlane := by
  obtain ⟨hF, hC⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).mp h
  obtain ⟨⟨hd, hp⟩, hf⟩ := (extraction_source_read E four v z).1.mp hF
  have hQ := (extraction_sum_read E four v z hd).2
  refine ⟨hd, hp, hf, ?_, ?_⟩
  · exact (hC (signedBase s (.var "x")) (by simp [extractionCut])).2
  · have h' := (hC (signedBase q (extractedSum four)) (by simp [extractionCut])).2
    change (q : ℂ) * evalWithPowers (I E) (K E) (Function.update v "x" z) (extractedSum four) ∈
      Complex.slitPlane at h'
    rwa [hQ] at h'

private theorem extraction_reduction (E : HeadInterpretation ℂ) (four : Bool) (s q : ℤ)
    (conditions : List Condition) :
    ReductionHoldsForAllExponents (I E) (K E) "x" conditions
      (undefinedOnBranchCutsOf (extractionBody four) (extractionCut four s q))
      (.app2 .mul (extractionFactor four s q) (.var "I1")) [("I1", extractionResidual four s q)] := by
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero ?_ fun v _ z hz => ?_
  · cases four <;> exact ⟨by decide, rfl⟩
  have he := fun x => (L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update v "x" x) ·)
  have hn := hz.mono fun x hx => extraction_cut_read E four s q v x ((he x _).2.2 hx)
  have h := hn.self_of_nhds
  have hr := hn.mono fun x hx => extraction_factor_read E four s q v x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2
  have h₀ : z ≠ 0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h.2.2.2.1)
  have hfact : sourceValue four v =ᶠ[𝓝 z] fun x => x ^ v "r" * extractedValue four v x :=
    (continuousAt_id.eventually_ne h₀).mono fun _ hx => extraction_value_factor four v hx
  have hD := hasDerivAt_monomial_power_extraction h.1.1 h.2.1 h.2.2.2.1 h.2.2.2.2
    (extraction_sum_diff four v z h.1).hasDerivAt hfact
  have H := hr.self_of_nhds
  refine ⟨⟨(he z _).2.1 H.2.1, trivial⟩, (he z _).2.1 H.1, ?_, ?_⟩
  · apply hD.congr_of_eventuallyEq
    exact hr.mono (fun x hx => ((he x _).1.symm.trans hx.2.2.1))
  · rw [← (he z _).1, ← (he z _).1, ← (he z _).1, H.2.2.1, H.2.2.2, evalWithPowers_undefinedOnBranchCutsOf,
      (extraction_source_read E four v z).2]
    have hs := Complex.slitPlane_ne_zero h.2.2.2.1
    have hq := Complex.slitPlane_ne_zero h.2.2.2.2
    have hn : chartDen four s q v z ≠ 0 := mul_ne_zero
      (by simp [Complex.cpow_eq_zero_iff, hs]) (by simp [Complex.cpow_eq_zero_iff, hq])
    rw [mul_assoc, ← mul_assoc ((chartDen four s q v z)⁻¹), inv_mul_cancel₀ hn, one_mul]


def extractionNonconstant (four : Bool) : Condition :=
  .pred Heads.nonconstantSymbol "x" (.args [extractedSum four]) (.args [])

def extractionHeads : List HeadSemantics := [Heads.nonconstant]

private theorem extraction_thin (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex extractionHeads)
    (four : Bool) (s q : ℤ) (hs : s ≠ 0) (hq : q ≠ 0) :
    BranchCutsAreThin (I E) (K E) "x" (extractionConditions four ++ [extractionNonconstant four])
      (extractionBody four) (extractionCut four s q) := by
  have nc := nonconstantHeadHasItsMeaning_complex (by simp [extractionHeads]) hE
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun v hc z ht e he => ?_
  have hE' := ht.mono fun x hx => ((extraction_source_read E four v x).1.mp hx).1.1
  have hQ := hE'.mono fun x hx => extraction_sum_read E four v x hx
  simp only [extractionCut, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun _ => ⟨trivial, trivial⟩,
      (HasNonzeroDerivativeNear.var z).const_mul (show (s : ℂ) ≠ 0 by exact_mod_cast hs)⟩
  · let Q : PartialFunction ℂ := ⟨fun x => evalWithPowers (I E) (K E) (Function.update v "x" x) (extractedSum four),
        fun x => DefinedWithPowers (I E) (K E) (Function.update v "x" x) (extractedSum four)⟩
    have hnc := hc (extractionNonconstant four) (List.mem_append_right _ (by simp))
    have hnc' : (I E).ext.pred Heads.nonconstantSymbol [Q] [] := hnc.2.2
    have hdef : ∀ᶠ x in 𝓝 z, Q.dom x := hQ.mono fun _ hx => hx.1
    have heq : Q.val =ᶠ[𝓝 z] extractedValue four v := hQ.mono fun _ hx => hx.2
    have hN : ¬ ∀ᶠ x in 𝓝 z, extractedValue four v x = extractedValue four v z := by
      intro H
      exact (nc Q).mp hnc' z hdef ((H.and heq).mono fun x hx => hx.2.trans (hx.1.trans heq.self_of_nhds.symm))
    have hd := hE'.mono fun x hx => extraction_sum_diff four v x hx
    obtain ⟨D, hD⟩ := (HasNonzeroDerivativeNear.of_not_eventually_const hd hN).const_mul
      (show (q : ℂ) ≠ 0 by exact_mod_cast hq)
    refine ⟨hdef.mono (fun _ hx => ⟨trivial, hx⟩), D, ?_⟩
    filter_upwards [hD, nhdsWithin_le_nhds (eventually_eventually_nhds.2 heq)] with x hx hex
    refine ⟨hx.1.congr_of_eventuallyEq (hex.mono ?_), hx.2⟩
    intro y hy
    change (q : ℂ) * Q.val y = _
    rw [hy]

def extractionChart (four : Bool) (s q : ℤ) (suffix : String) : CalculusRule :=
  let r := extractionOriginal four
  { r with
    id := r.id ++ suffix
    body := extractionBody four
    independent := r.independent.filter (· != "Fx")
    conditions := extractionConditions four ++ [extractionNonconstant four]
    offCutComplex := extractionCut four s q
    result := .app2 .mul (extractionFactor four s q) (.var "I1")
    integrals := [("I1", extractionResidual four s q)] }

private theorem extraction_chart_holds (four : Bool) (s q : ℤ) (suffix : String)
    (hs : s ≠ 0) (hq : q ≠ 0) :
    (extractionChart four s q suffix).HoldsOffAllCutsWithHeads extractionHeads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, extractionHeads, Heads.nonconstant, Heads.nonconstantSymbol], fun E hE => ?_⟩
  cases four <;> exact ⟨extraction_thin E hE _ s q hs hq, extraction_reduction E _ s q _⟩


def extractionSamplePoint : ℂ := 1 + Complex.I

private theorem extraction_sample_exponents (four : Bool) (x : ℂ) (hx : x ≠ 0) :
    SourceExponentsDefined four extractionSample x := by
  exact ⟨.inr ⟨hx, 1, by norm_num [extractionSample]⟩, .inr ⟨hx, 2, by norm_num [extractionSample]⟩,
    .inr ⟨hx, 3, by norm_num [extractionSample]⟩, fun _ => .inr ⟨hx, 4, by norm_num [extractionSample]⟩⟩

private def extractedSamplePolynomial (four : Bool) (x : ℂ) : ℂ :=
  -3 + x + x ^ 2 + if four then x ^ 3 else 0

private theorem extraction_sample_eq (four : Bool) : extractedValue four extractionSample = extractedSamplePolynomial four := by
  funext z
  cases four <;> norm_num [extractedValue, extractedSamplePolynomial, extractionSample, Complex.cpow_ofNat]

private theorem extraction_sample_nconst (four : Bool) (t : ℂ) :
    ¬ ∀ᶠ x in 𝓝 t, extractedSamplePolynomial four x = extractedSamplePolynomial four t := by
  intro h
  have hd : Differentiable ℂ (extractedSamplePolynomial four) := by
    cases four
    · change Differentiable ℂ (fun x : ℂ => -3 + x + x ^ 2 + 0)
      fun_prop
    · change Differentiable ℂ (fun x : ℂ => -3 + x + x ^ 2 + x ^ 3)
      fun_prop
  have eq := ((hd.differentiableOn (s := Set.univ)).analyticOnNhd isOpen_univ).eq_of_eventuallyEq
    (analyticOnNhd_const (v := extractedSamplePolynomial four t)) h
  have h01 := (congrFun eq 0).trans (congrFun eq 1).symm
  cases four <;> norm_num [extractedSamplePolynomial] at h01

private theorem extraction_sample_point_ne : extractionSamplePoint ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  norm_num [extractionSamplePoint] at this

private theorem extraction_sample_chart (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex extractionHeads)
    (four : Bool) (s q : ℤ) (hs : s ≠ 0) (hq : q ≠ 0) (suffix : String) :
    let r := extractionChart four s q suffix
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  let S := extractionWeightSample E
  have hS : S.Admits HeadSemantics.complex extractionHeads := by
    intro hd hm m hEq
    have H := hE hd hm m hEq
    cases m <;> exact H
  refine ⟨extractionSample, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact extraction_sample_guards S four c (List.mem_filter.1 hc).1
    obtain rfl := List.mem_singleton.1 hc
    let Q : PartialFunction ℂ := ⟨fun x => evalWithPowers (I S) (K S) (Function.update extractionSample "x" x) (extractedSum four),
        fun x => DefinedWithPowers (I S) (K S) (Function.update extractionSample "x" x) (extractedSum four)⟩
    have hQ (x : ℂ) (hx : x ≠ 0) := extraction_sum_read S four extractionSample x (extraction_sample_exponents four x hx)
    refine ⟨trivial, ⟨⟨extractionSamplePoint, (hQ _ extraction_sample_point_ne).1⟩, trivial⟩, ?_⟩
    have nc := nonconstantHeadHasItsMeaning_complex (by simp [extractionHeads]) hS
    apply (nc Q).mpr
    intro t hd hc
    have h0 : ∀ᶠ x : ℂ in 𝓝 t, Q.val x = extractedSamplePolynomial four x := by
      have hne : ∀ᶠ x : ℂ in 𝓝 t, x ≠ 0 := by
        by_cases ht : t = 0
        · have H (x : ℂ) (hx : Q.dom x) : x ≠ 0 := by
            intro hh; subst x
            cases four <;> simp [Q, extractedSum, DefinedWithPowers, evalWithPowers, extractionSample,
              PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff] at hx
          exact hd.mono H
        · exact continuousAt_id.eventually_ne ht
      exact hne.mono fun x hx => (hQ x hx).2.trans (congrFun (extraction_sample_eq four) x)
    exact extraction_sample_nconst four t ((hc.and h0).mono fun x hx => hx.2.symm.trans (hx.1.trans h0.self_of_nhds))
  · have hCs : Continuous (fun x : ℂ => (s : ℂ) * x) := by fun_prop
    have hCq : Continuous (fun x : ℂ => (q : ℂ) * extractedValue four extractionSample x) := by
      rw [extraction_sample_eq]
      cases four
      · change Continuous (fun x : ℂ => (q : ℂ) * (-3 + x + x ^ 2 + 0))
        fun_prop
      · change Continuous (fun x : ℂ => (q : ℂ) * (-3 + x + x ^ 2 + x ^ 3))
        fun_prop
    have hCP : Continuous (sourceValue four extractionSample) := by
      have he : sourceValue four extractionSample = fun x => extractionSampleBase four x := by
        funext x
        cases four <;> norm_num [sourceValue, extractionSample, Complex.cpow_ofNat, extractionSampleBase]
      rw [he]
      cases four
      · change Continuous (fun x : ℂ => -3 * x + x ^ 2 + x ^ 3 + 0)
        fun_prop
      · change Continuous (fun x : ℂ => -3 * x + x ^ 2 + x ^ 3 + x ^ 4)
        fun_prop
    have hS : (s : ℂ) * extractionSamplePoint ∈ Complex.slitPlane := .inr (by
      simpa [extractionSamplePoint, Complex.mul_im] using (show (s : ℝ) ≠ 0 by exact_mod_cast hs))
    have hQ : (q : ℂ) * extractedValue four extractionSample extractionSamplePoint ∈ Complex.slitPlane := by
      rw [extraction_sample_eq]
      right
      have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq
      cases four <;> norm_num [extractedSamplePolynomial, extractionSamplePoint, pow_succ, Complex.mul_im,
        Complex.mul_re, Complex.add_im, Complex.add_re, hq']
    have hP : sourceValue four extractionSample extractionSamplePoint ∈ Complex.slitPlane := by
      right
      cases four <;> norm_num [sourceValue, extractionSample, extractionSamplePoint, Complex.cpow_ofNat,
        pow_succ, Complex.mul_im, Complex.mul_re, Complex.add_im, Complex.add_re]
    filter_upwards [continuousAt_id.eventually_ne extraction_sample_point_ne,
      hCs.continuousAt (Complex.isOpen_slitPlane.mem_nhds hS),
      hCq.continuousAt (Complex.isOpen_slitPlane.mem_nhds hQ),
      hCP.continuousAt (Complex.isOpen_slitPlane.mem_nhds hP)] with x hx hs hq hp
    have hd := extraction_sample_exponents four x hx
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
      ⟨(extraction_source_read S four extractionSample x).1.2 ⟨⟨hd, .inl hp⟩, .inl rfl⟩, ?_⟩
    intro e he
    change e ∈ extractionCut four s q at he
    simp only [extractionCut, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · exact ⟨⟨trivial, trivial⟩, hs⟩
    · have H := extraction_sum_read S four extractionSample x hd
      refine ⟨⟨trivial, H.1⟩, ?_⟩
      change (q : ℂ) * evalWithPowers (I S) (K S) (Function.update extractionSample "x" x) (extractedSum four) ∈ Complex.slitPlane
      rw [H.2]
      exact hq


/-! Each literal sign pair is an exportable chart. In particular, no sign
parameter has to be inferred from the source matcher. -/
/-- Extract the monomial with the `PP` choice of signs. -/
def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPP : CalculusRule :=
  extractionChart false 1 1 "ComplexChartPP"

def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPP.heads : List HeadSemantics := extractionHeads

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPP_holds_complex :
    rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPP.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPP.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_chart_holds false 1 1 "ComplexChartPP" (by decide) (by decide)

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPP_applies_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPP.heads) :
    let r := rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPP
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_sample_chart E hE false 1 1 (by decide) (by decide) "ComplexChartPP"

/-- Extract the monomial with the `PN` choice of signs. -/
def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPN : CalculusRule :=
  extractionChart false 1 (-1) "ComplexChartPN"

def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPN.heads : List HeadSemantics := extractionHeads

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPN_holds_complex :
    rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPN.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPN.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_chart_holds false 1 (-1) "ComplexChartPN" (by decide) (by decide)

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPN_applies_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPN.heads) :
    let r := rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartPN
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_sample_chart E hE false 1 (-1) (by decide) (by decide) "ComplexChartPN"

/-- Extract the monomial with the `NP` choice of signs. -/
def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNP : CalculusRule :=
  extractionChart false (-1) 1 "ComplexChartNP"

def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNP.heads : List HeadSemantics := extractionHeads

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNP_holds_complex :
    rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNP.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNP.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_chart_holds false (-1) 1 "ComplexChartNP" (by decide) (by decide)

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNP_applies_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNP.heads) :
    let r := rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNP
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_sample_chart E hE false (-1) 1 (by decide) (by decide) "ComplexChartNP"

/-- Extract the monomial with the `NN` choice of signs. -/
def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNN : CalculusRule :=
  extractionChart false (-1) (-1) "ComplexChartNN"

def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNN.heads : List HeadSemantics := extractionHeads

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNN_holds_complex :
    rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNN.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNN.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_chart_holds false (-1) (-1) "ComplexChartNN" (by decide) (by decide)

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNN_applies_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNN.heads) :
    let r := rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexChartNN
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_sample_chart E hE false (-1) (-1) (by decide) (by decide) "ComplexChartNN"

/-- Extract the monomial with the `PP` choice of signs. -/
def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPP : CalculusRule :=
  extractionChart true 1 1 "ComplexChartPP"

def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPP.heads : List HeadSemantics := extractionHeads

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPP_holds_complex :
    rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPP.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPP.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_chart_holds true 1 1 "ComplexChartPP" (by decide) (by decide)

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPP_applies_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPP.heads) :
    let r := rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPP
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_sample_chart E hE true 1 1 (by decide) (by decide) "ComplexChartPP"

/-- Extract the monomial with the `PN` choice of signs. -/
def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPN : CalculusRule :=
  extractionChart true 1 (-1) "ComplexChartPN"

def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPN.heads : List HeadSemantics := extractionHeads

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPN_holds_complex :
    rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPN.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPN.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_chart_holds true 1 (-1) "ComplexChartPN" (by decide) (by decide)

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPN_applies_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPN.heads) :
    let r := rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartPN
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_sample_chart E hE true 1 (-1) (by decide) (by decide) "ComplexChartPN"

/-- Extract the monomial with the `NP` choice of signs. -/
def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNP : CalculusRule :=
  extractionChart true (-1) 1 "ComplexChartNP"

def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNP.heads : List HeadSemantics := extractionHeads

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNP_holds_complex :
    rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNP.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNP.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_chart_holds true (-1) 1 "ComplexChartNP" (by decide) (by decide)

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNP_applies_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNP.heads) :
    let r := rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNP
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_sample_chart E hE true (-1) 1 (by decide) (by decide) "ComplexChartNP"

/-- Extract the monomial with the `NN` choice of signs. -/
def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNN : CalculusRule :=
  extractionChart true (-1) (-1) "ComplexChartNN"

def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNN.heads : List HeadSemantics := extractionHeads

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNN_holds_complex :
    rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNN.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNN.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_chart_holds true (-1) (-1) "ComplexChartNN" (by decide) (by decide)

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNN_applies_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNN.heads) :
    let r := rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexChartNN
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_sample_chart E hE true (-1) (-1) (by decide) (by decide) "ComplexChartNN"


section Constant

/-- The exact coefficient conditions for the extracted sum to be constant,
under the source conditions. All the nonconstant powers must cancel. -/
def extractionConstantConditions (four : Bool) : List Condition :=
  let eq := Condition.eq
  let v := Expr.var
  let sum := Expr.app2 .add (v "b") (v "c")
  [eq (v "s") (v "t")] ++ if four then
    [eq (v "s") (v "q"), eq (.app2 .add sum (v "d")) (.int 0)]
  else [eq sum (.int 0)]

private def ConstantExtraction (four : Bool) (v : String → ℂ) : Prop :=
  v "s" = v "t" ∧ if four then v "s" = v "q" ∧ v "b" + v "c" + v "d" = 0 else v "b" + v "c" = 0

private theorem extraction_constant_conditions_iff (E : HeadInterpretation ℂ) (four : Bool) (v : String → ℂ) :
    (∀ c ∈ extractionConstantConditions four, ConditionHoldsWithPowers (I E) (K E) v c) ↔
      ConstantExtraction four v := by
  cases four <;> simp [extractionConstantConditions, ConstantExtraction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]

private theorem extracted_value_constant {four : Bool} {v : String → ℂ} (h : ConstantExtraction four v) (x : ℂ) :
    extractedValue four v x = v "a" := by
  cases four
  · have hs : v "s" = v "t" := h.1
    have hbc : v "b" + v "c" = 0 := h.2
    simp only [extractedValue, Bool.false_eq_true, ite_false, ← hs]
    linear_combination x ^ (v "s" - v "r") * hbc
  · have hs : v "s" = v "t" := h.1
    have hq : v "s" = v "q" := h.2.1
    have hbcd : v "b" + v "c" + v "d" = 0 := h.2.2
    simp only [extractedValue, ite_true, ← hs, ← hq]
    linear_combination x ^ (v "s" - v "r") * hbcd

private theorem extraction_constant_necessary (E : HeadInterpretation ℂ) {four : Bool} {v : String → ℂ}
    (h : ∀ c ∈ extractionConditions four, ConditionHoldsWithPowers (I E) (K E) v c)
    {t : ℂ} (hd : ∀ᶠ x in 𝓝 t, DefinedWithPowers (I E) (K E) (Function.update v "x" x) (extractedSum four))
    (hc : ∀ᶠ x in 𝓝 t, evalWithPowers (I E) (K E) (Function.update v "x" x) (extractedSum four) =
      evalWithPowers (I E) (K E) (Function.update v "x" t) (extractedSum four)) : ConstantExtraction four v := by
  have diff_ne (k : String) (hk : .gt (.app2 .add (.var k) (.app2 .mul (.int (-1)) (.var "r"))) (.int 0) ∈
      (extractionConditions four)) : v k - v "r" ≠ 0 := by
    intro hz
    have H := (h _ hk).2.2.2.2
    simp [evalWithPowers, ← sub_eq_add_neg, hz] at H
  have hd' := hd
  have read : (fun x => evalWithPowers (I E) (K E) (Function.update v "x" x) (extractedSum four)) = extractedValue four v := by
    funext x
    cases four <;> simp [extractedSum, extractedValue, evalWithPowers, PowerExtension.complexWithHeads]
  have he := hc.mono fun x hx => (congrFun read x).symm.trans (hx.trans (congrFun read t))
  have coeff_ne (n : String) (hn : Condition.ne (.var n) (.int 0) ∈ extractionConditions four) : v n ≠ 0 := by
    simpa [evalWithPowers] using (h _ hn).2.2
  have hb := coeff_ne "b" (by cases four <;> simp [extractionConditions, extractionOriginal, rubi01_03_03Rule022PowerOfXPowerSumRewriting,
      rubi01_03_03Rule023PowerOfXPowerSumRewriting])
  have hs := diff_ne "s" (by cases four <;> simp [extractionConditions, extractionOriginal, rubi01_03_03Rule022PowerOfXPowerSumRewriting,
      rubi01_03_03Rule023PowerOfXPowerSumRewriting])
  have ht := diff_ne "t" (by cases four <;> simp [extractionConditions, extractionOriginal, rubi01_03_03Rule022PowerOfXPowerSumRewriting,
      rubi01_03_03Rule023PowerOfXPowerSumRewriting])
  cases four
  · have hd'' : ∀ᶠ x in 𝓝 t, PowerExtension.complex.powDefined x (v "s" - v "r") ∧
        PowerExtension.complex.powDefined x (v "t" - v "r") := by
      simpa [extractedSum, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex] using hd'
    obtain ⟨h₁, h₂⟩ := constant_cpow_sum_two hb hs ht hd'' he
    exact ⟨sub_left_inj.mp h₁, h₂⟩
  · have hcc := coeff_ne "c" (by simp [extractionConditions, extractionOriginal, rubi01_03_03Rule023PowerOfXPowerSumRewriting])
    have hdd := coeff_ne "d" (by simp [extractionConditions, extractionOriginal, rubi01_03_03Rule023PowerOfXPowerSumRewriting])
    have hq := diff_ne "q" (by simp [extractionConditions, extractionOriginal, rubi01_03_03Rule023PowerOfXPowerSumRewriting])
    have hd'' : ∀ᶠ x in 𝓝 t, PowerExtension.complex.powDefined x (v "s" - v "r") ∧
        PowerExtension.complex.powDefined x (v "t" - v "r") ∧ PowerExtension.complex.powDefined x (v "q" - v "r") := by
      simpa [extractedSum, DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex, and_assoc] using hd'
    obtain ⟨h₁, h₂, h₃⟩ := constant_cpow_sum_three hb hcc hdd hs ht hq hd'' he
    exact ⟨sub_left_inj.mp h₁, sub_left_inj.mp h₂, h₃⟩


def extractionConstantDen (s : ℤ) : Expr :=
  .pow (signedBase s (.var "x")) (.app2 .mul (.var "p") (.var "r"))

def extractionConstantFactor (four : Bool) (s : ℤ) : Expr :=
  .app2 .mul (.pow (sourceSum four) (.var "p")) (.pow (extractionConstantDen s) (.int (-1)))

def extractionConstantResidual (s : ℤ) : Expr := .app2 .mul (extractionConstantDen s) extractionWeight

def extractionConstantChart (four : Bool) (s : ℤ) (suffix : String) : CalculusRule :=
  let r := extractionOriginal four
  { r with
    id := r.id ++ suffix
    body := extractionBody four
    independent := r.independent.filter (· != "Fx")
    conditions := extractionConditions four ++ extractionConstantConditions four
    offCutComplex := [signedBase s (.var "x")]
    result := .app2 .mul (extractionConstantFactor four s) (.var "I1")
    integrals := [("I1", extractionConstantResidual s)] }

private abbrev constChartDen (s : ℤ) (v : String → ℂ) (z : ℂ) : ℂ :=
  ((s : ℂ) * z) ^ (v "p" * v "r")

private theorem extraction_constant_read (E : HeadInterpretation ℂ) (four : Bool) (s : ℤ)
    (v : String → ℂ) (z : ℂ) (hd : SourceExponentsDefined four v z)
    (hp : PowerExtension.complex.powDefined (sourceValue four v z) (v "p"))
    (hf : E.fnDefined "Fx" [z]) (hs : (s : ℂ) * z ∈ Complex.slitPlane) :
    let ρ := Function.update v "x" z
    DefinedWithPowers (I E) (K E) ρ (extractionConstantFactor four s) ∧
    DefinedWithPowers (I E) (K E) ρ (extractionConstantResidual s) ∧
    evalWithPowers (I E) (K E) ρ (extractionConstantFactor four s) =
      sourceValue four v z ^ v "p" * (constChartDen s v z)⁻¹ ∧
    evalWithPowers (I E) (K E) ρ (extractionConstantResidual s) = constChartDen s v z * E.fn "Fx" [z] := by
  have hN : constChartDen s v z ≠ 0 := by simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero hs]
  have hP := (extraction_source_read E four v z).1.mpr ⟨⟨hd, hp⟩, hf⟩
  have hD : DefinedWithPowers (I E) (K E) (Function.update v "x" z) (extractionConstantDen s) ∧
      evalWithPowers (I E) (K E) (Function.update v "x" z) (extractionConstantDen s) = constChartDen s v z := by
    simp only [extractionConstantDen, signedBase, DefinedWithPowers, evalWithPowers,
      Function.update_self, Function.update_of_ne (by decide : "p" ≠ "x"),
      Function.update_of_ne (by decide : "r" ≠ "x"), true_and, and_true, Expr.closed,
      Bool.false_and, Bool.false_eq_true, false_and, false_or]
    exact ⟨.inl hs, rfl⟩
  have hP' : DefinedWithPowers (I E) (K E) (Function.update v "x" z) (.pow (sourceSum four) (.var "p")) ∧
      evalWithPowers (I E) (K E) (Function.update v "x" z) (.pow (sourceSum four) (.var "p")) = sourceValue four v z ^ v "p" := by
    constructor
    · cases four <;> exact hP.1
    · cases four <;> simp [sourceSum, sourceValue, evalWithPowers, PowerExtension.complexWithHeads]
  simp only [extractionConstantFactor, extractionConstantResidual, extractionWeight, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, extraction_ext,
    hD.1, hD.2, Function.update_self, hf, true_and, and_true,
    Expr.closed, Bool.false_and, Bool.false_eq_true, false_and, false_or, Bool.true_eq, Int.cast_neg, Int.cast_one,
    toInt?_neg_one, Option.some.injEq]
  have hPow : (K E).pow (constChartDen s v z) (-1) = (constChartDen s v z)⁻¹ := Complex.cpow_neg_one _
  simp only [DefinedWithPowers, evalWithPowers, true_and, and_true, Expr.closed,
    Bool.false_and, Bool.false_eq_true, false_and, false_or] at hP'
  rw [hPow]
  exact ⟨⟨hP'.1, .inl ⟨-1, rfl, fun _ => hN⟩⟩, by rw [hP'.2]⟩

private theorem extraction_constant_reduction (E : HeadInterpretation ℂ) (four : Bool) (s : ℤ) (suffix : String) :
    let r := extractionConstantChart four s suffix
    ReductionHoldsForAllExponents (I E) (K E) "x" r.conditions
      (undefinedOnBranchCutsOf r.body r.offCutComplex) r.result r.integrals := by
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero ?_ fun v hc z hz => ?_
  · cases four <;> exact ⟨by decide, rfl⟩
  have hC : ConstantExtraction four v := (extraction_constant_conditions_iff E four v).1 fun c hm =>
    L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc c (List.mem_append_right _ hm)
  have he := fun x => (L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update v "x" x) ·)
  have hn : ∀ᶠ x in 𝓝 z, (SourceExponentsDefined four v x ∧
      PowerExtension.complex.powDefined (sourceValue four v x) (v "p")) ∧ E.fnDefined "Fx" [x] ∧ (s : ℂ) * x ∈ Complex.slitPlane :=
    hz.mono fun x hx => by
    have h := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 ((he x _).2.2 hx)
    have hs : (s : ℂ) * x ∈ Complex.slitPlane := (h.2 (signedBase s (.var "x")) (by simp [extractionConstantChart])).2
    obtain ⟨hP, hF⟩ := (extraction_source_read E four v x).1.mp h.1
    exact ⟨hP, hF, hs⟩
  have h := hn.self_of_nhds
  have hr := hn.mono fun x hx => extraction_constant_read E four s v x hx.1.1 hx.1.2 hx.2.1 hx.2.2
  have hz0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero h.2.2)
  have hfact : sourceValue four v =ᶠ[𝓝 z] fun x => x ^ v "r" * v "a" :=
    (continuousAt_id.eventually_ne hz0).mono fun x hx => by rw [extraction_value_factor four v (show x ≠ 0 from hx), extracted_value_constant hC]
  have ha : v "a" ≠ 0 := by
    intro e
    have h0 := PowerDerivativeLaws.complex.ne_zero _ _ h.1.2
    apply h0
    simp [hfact.self_of_nhds, e]
  have ha' : (v "a")⁻¹ * v "a" ∈ Complex.slitPlane := by
    rw [inv_mul_cancel₀ ha]
    exact .inl (by norm_num)
  have hD := hasDerivAt_monomial_power_extraction h.1.1.1 h.1.2 h.2.2 ha'
    (hasDerivAt_const z (v "a")) hfact
  simp only [inv_mul_cancel₀ ha, Complex.one_cpow, mul_one] at hD
  have H := hr.self_of_nhds
  refine ⟨⟨(he z _).2.1 H.2.1, trivial⟩, (he z _).2.1 H.1, ?_, ?_⟩
  · exact hD.congr_of_eventuallyEq (hr.mono fun x hx => (he x _).1.symm.trans hx.2.2.1)
  · rw [← (he z _).1, ← (he z _).1, ← (he z _).1, H.2.2.1, H.2.2.2, evalWithPowers_undefinedOnBranchCutsOf,
      show (extractionConstantChart four s suffix).body = extractionBody four from rfl,
      (extraction_source_read E four v z).2]
    have hN : constChartDen s v z ≠ 0 := by simp [Complex.cpow_eq_zero_iff, Complex.slitPlane_ne_zero h.2.2]
    rw [mul_assoc, ← mul_assoc ((constChartDen s v z)⁻¹), inv_mul_cancel₀ hN, one_mul]

private theorem extraction_constant_holds (four : Bool) (s : ℤ) (suffix : String) (hs : s ≠ 0) :
    (extractionConstantChart four s suffix).HoldsOffAllCutsWithHeads [] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  have hthin : BranchCutsAreThin (I E) (K E) "x" (extractionConstantChart four s suffix).conditions
      (extractionBody four) [signedBase s (.var "x")] := by
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun _ _ t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    exact ⟨.of_forall fun _ => ⟨trivial, trivial⟩,
      (HasNonzeroDerivativeNear.var t).const_mul (show (s : ℂ) ≠ 0 by exact_mod_cast hs)⟩
  cases four <;> exact ⟨hthin, extraction_constant_reduction E _ s suffix⟩


private def constantExtractionSample (four : Bool) : String → ℂ
  | "t" | "q" => 2
  | "c" => if four then 1 else -1
  | "d" => if four then -2 else 1
  | k => extractionSample k

private theorem extraction_constant_applies (E : HeadInterpretation ℂ) (four : Bool) (s : ℤ) (suffix : String)
    (hs : s ≠ 0) :
    let r := extractionConstantChart four s suffix
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  let S := extractionWeightSample E
  let v := constantExtractionSample four
  have hc : ConstantExtraction four v := by
    cases four <;> norm_num [v, ConstantExtraction, constantExtractionSample, extractionSample]
  refine ⟨v, ?_, ?_⟩
  · intro c hm
    rcases List.mem_append.1 hm with hm | hm
    · have hall : ∀ c ∈ (extractionOriginal four).conditions, ConditionHoldsWithPowers (I S) (K S) v c := by
        have hi : intValue? (1 / 2 : ℂ) = none := Option.eq_none_iff_forall_not_mem.mpr fun k hk =>
          extraction_sample_noninteger ⟨k, (intValue?_eq_some_iff _ _).1 hk⟩
        cases four <;> simp [extractionOriginal, rubi01_03_03Rule022PowerOfXPowerSumRewriting,
          rubi01_03_03Rule023PowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
          v, constantExtractionSample, extractionSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
        all_goals (norm_num; intro k hk; rw [hi] at hk; cases hk)
      exact hall c (List.mem_filter.1 hm).1
    · exact (extraction_constant_conditions_iff S four v).2 hc c hm
  · have hS : (s : ℂ) * extractionSamplePoint ∈ Complex.slitPlane := .inr (by
      simpa [extractionSamplePoint, Complex.mul_im] using (show (s : ℝ) ≠ 0 by exact_mod_cast hs))
    have hP : extractionSamplePoint * (-3 : ℂ) ∈ Complex.slitPlane := .inr (by
      norm_num [extractionSamplePoint, Complex.mul_im])
    have hDs : Continuous (fun x : ℂ => (s : ℂ) * x) := by fun_prop
    have hDp : Continuous (fun x : ℂ => x * (-3 : ℂ)) := by fun_prop
    filter_upwards [hDs.continuousAt (Complex.isOpen_slitPlane.mem_nhds hS),
      hDp.continuousAt (Complex.isOpen_slitPlane.mem_nhds hP)] with x hs hp
    have h0 := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hs)
    have h₁ : PowerExtension.complex.powDefined x 1 := .inr ⟨h0, 1, by norm_num⟩
    have h₂ : PowerExtension.complex.powDefined x 2 := .inr ⟨h0, 2, by norm_num⟩
    have hd : SourceExponentsDefined four v x := ⟨h₁, h₂, h₂, fun _ => h₂⟩
    have hb : sourceValue four v x ∈ Complex.slitPlane := by
      rw [extraction_value_factor four v h0, extracted_value_constant hc]
      simpa [v, constantExtractionSample, extractionSample] using hp
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2
      ⟨(extraction_source_read S four v x).1.2 ⟨⟨hd, .inl hb⟩, .inl rfl⟩, ?_⟩
    intro e he
    obtain rfl := List.mem_singleton.1 he
    exact ⟨⟨trivial, trivial⟩, hs⟩

/-- Every source point belongs to at least one of the six charts for its rule. -/
theorem monomial_power_extraction_chart_coverage (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex extractionHeads) (four : Bool) (v : String → ℂ) (t : ℂ)
    (hc : ∀ c ∈ extractionConditions four, ConditionHoldsWithPowers (I E) (K E) v c)
    (ht : ∀ᶠ x in 𝓝 t, DefinedWithPowers (I E) (K E) (Function.update v "x" x) (extractionBody four)) :
    ∃ r : CalculusRule, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I E) (K E) v c) ∧
      (∀ᶠ x in 𝓝 t, DefinedWithPowers (I E) (K E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex)) ∧
      ((∃ s q : ℤ, (s = 1 ∨ s = -1) ∧ (q = 1 ∨ q = -1) ∧ r = extractionChart four s q
        (if s = 1 then if q = 1 then "ComplexChartPP" else "ComplexChartPN"
        else if q = 1 then "ComplexChartNP" else "ComplexChartNN")) ∨
      (∃ s : ℤ, (s = 1 ∨ s = -1) ∧ r = extractionConstantChart four s
        (if s = 1 then "ComplexConstantP" else "ComplexConstantN"))) := by
  have hd := ht.mono fun x hx => (extraction_source_read E four v x).1.mp hx
  have hd₀ := hd.self_of_nhds.1
  have h0 := PowerDerivativeLaws.complex.ne_zero _ _ hd₀.1.1
  have hQ := hd.mono fun x hx => extraction_sum_read E four v x hx.1.1
  have hq0 : extractedValue four v t ≠ 0 := by
    intro he
    have hn := PowerDerivativeLaws.complex.ne_zero _ _ hd₀.2
    exact hn (by rw [extraction_value_factor four v h0, he, mul_zero])
  obtain ⟨s, q, hS, hQ', hs, hq⟩ := monomial_extraction_charts h0 hq0
  have hsN := ((continuous_id.const_mul (s : ℂ)).continuousAt (Complex.isOpen_slitPlane.mem_nhds hs))
  by_cases hconst : ConstantExtraction four v
  · refine ⟨extractionConstantChart four s _, ?_, ?_, .inr ⟨s, hS, rfl⟩⟩
    · intro c hm
      exact (List.mem_append.1 hm).elim (hc c) ((extraction_constant_conditions_iff E four v).2 hconst c)
    · filter_upwards [ht, hsN] with x hx hxS
      refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hx, ?_⟩
      intro e he
      obtain rfl := List.mem_singleton.1 he
      exact ⟨⟨trivial, trivial⟩, hxS⟩
  · refine ⟨extractionChart four s q _, ?_, ?_, .inl ⟨s, q, hS, hQ', rfl⟩⟩
    · intro c hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hc c hm
      obtain rfl := List.mem_singleton.1 hm
      let Q : PartialFunction ℂ := ⟨fun x => evalWithPowers (I E) (K E) (Function.update v "x" x) (extractedSum four),
        fun x => DefinedWithPowers (I E) (K E) (Function.update v "x" x) (extractedSum four)⟩
      refine ⟨trivial, ⟨⟨t, hQ.self_of_nhds.1⟩, trivial⟩, ?_⟩
      apply (nonconstantHeadHasItsMeaning_complex (by simp [extractionHeads]) hE Q).mpr
      exact fun _ hD hC => hconst (extraction_constant_necessary E hc hD hC)
    · have hqN := ((extraction_sum_diff four v t hd₀.1).continuousAt.const_mul (q : ℂ))
        (Complex.isOpen_slitPlane.mem_nhds hq)
      filter_upwards [ht, hsN, hqN, hQ] with x hx hxS hxQ hr
      refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hx, ?_⟩
      intro e he
      change e ∈ extractionCut four s q at he
      simp only [extractionCut, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨⟨trivial, trivial⟩, hxS⟩
      · refine ⟨⟨trivial, hr.1⟩, ?_⟩
        change (q : ℂ) * evalWithPowers (I E) (K E) (Function.update v "x" x) (extractedSum four) ∈ Complex.slitPlane
        rw [hr.2]
        exact hxQ

/-- Cancel the constant extracted sum with the `P` sign on `x`. -/
def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantP : CalculusRule :=
  extractionConstantChart false 1 "ComplexConstantP"

def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantP.heads : List HeadSemantics := []

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantP_holds_complex :
    rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantP.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantP.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_constant_holds false 1 "ComplexConstantP" (by decide)

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantP_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantP
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_constant_applies E false 1 "ComplexConstantP" (by decide)

/-- Cancel the constant extracted sum with the `N` sign on `x`. -/
def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantN : CalculusRule :=
  extractionConstantChart false (-1) "ComplexConstantN"

def rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantN.heads : List HeadSemantics := []

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantN_holds_complex :
    rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantN.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantN.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_constant_holds false (-1) "ComplexConstantN" (by decide)

theorem rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantN_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_03Rule022PowerOfXPowerSumRewritingComplexConstantN
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_constant_applies E false (-1) "ComplexConstantN" (by decide)

/-- Cancel the constant extracted sum with the `P` sign on `x`. -/
def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantP : CalculusRule :=
  extractionConstantChart true 1 "ComplexConstantP"

def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantP.heads : List HeadSemantics := []

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantP_holds_complex :
    rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantP.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantP.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_constant_holds true 1 "ComplexConstantP" (by decide)

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantP_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantP
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_constant_applies E true 1 "ComplexConstantP" (by decide)

/-- Cancel the constant extracted sum with the `N` sign on `x`. -/
def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantN : CalculusRule :=
  extractionConstantChart true (-1) "ComplexConstantN"

def rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantN.heads : List HeadSemantics := []

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantN_holds_complex :
    rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantN.HoldsForAllExponentsWithHeads
      rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantN.heads .complex := .of_off_all_cuts (by decide) <|
  extraction_constant_holds true (-1) "ComplexConstantN" (by decide)

theorem rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantN_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_03Rule023PowerOfXPowerSumRewritingComplexConstantN
    let S := extractionWeightSample E
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (I S) (K S) v c) ∧
      ∀ᶠ x in 𝓝 extractionSamplePoint, DefinedWithPowers (I S) (K S) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) :=
  extraction_constant_applies E true (-1) "ComplexConstantN" (by decide)

end Constant

end Charts

end OSR.Rubi
