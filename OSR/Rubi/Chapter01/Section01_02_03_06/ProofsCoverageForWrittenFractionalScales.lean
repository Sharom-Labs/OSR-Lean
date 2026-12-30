module

public import OSR.Heads.Polynomial
public import OSR.Rubi.Chapter01.Section01_02_03_06.ProofsPositiveSquareRootScaleFactors
public import OSR.Toolkit.VariantCoverage
import OSR.Rubi.Chapter01.Section01_02_03_06.ProofsLocallyConstantFactor

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "plus" => rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting
local notation "minus" => rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting
local notation "plusScale" => rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale
local notation "minusScale" => rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAtPositiveScale

/-- Common written selectors for the two fractional-order rewrites, with a signed shift of one half. -/
def trinomialFractionalScaleSelectors (sign : ℤ) : List Condition :=
  let shifted := Expr.app2 .add (.var "m") (.app2 .mul (.int sign) (.pow (.int 2) (.int (-1))))
  [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0),
    .rat (.var "n"), .nint (.var "n"), .int shifted,
    if sign = 1 then .gt shifted (.int 0) else .gt (.int 0) shifted]

/-- The printed selectors for list rule #13, without the added sign test on the scale. -/
def rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten : CalculusRule :=
  { rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten"
    conditions := trinomialFractionalScaleSelectors 1 }

/-- The printed selectors for list rule #14, without the added sign test on the scale. -/
def rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten : CalculusRule :=
  { rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten"
    conditions := trinomialFractionalScaleSelectors (-1) }

local notation "plusWritten" => rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten
local notation "minusWritten" => rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten

noncomputable def rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten.heads : List HeadSemantics := [Heads.isPolynomial]
noncomputable def rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten.heads : List HeadSemantics := [Heads.isPolynomial]

private noncomputable def witnessHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [(Heads.isPolynomial.sym, Heads.isPolynomialMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem witness_heads_admits : witnessHeads.Admits HeadSemantics.real [Heads.isPolynomial] := by
  simp [witnessHeads, HeadInterpretation.Admits, HeadInterpretation.GivesMeaning, Heads.isPolynomial,
    HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomialMeaning]

local macro "readScales" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, DefinedArgumentsWithPowers, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, intValue?_eq_some_iff, Function.update, Real.rpow_neg_one, Real.rpow_natCast,
    trinomialFractionalScaleSelectors,
    rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten,
    rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten,
    rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting,
    rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting] $loc)

private theorem scale_positive {E : HeadInterpretation ℝ} {env : String → ℝ} {t : ℝ}
    (hn : ∀ k : ℤ, env "n" ≠ k) (hm : ∀ k : ℤ, env "m" ≠ k)
    (hd : (CoverageReading.real E).defined plus (Function.update env "x" t) (plus).body) : 0 < env "d" := by
  readScales [hm, hn] at hd
  have hp : 0 < t := by tauto
  have hdt : 0 < env "d" * t := by tauto
  exact pos_of_mul_pos_left hdt hp.le

private theorem shifted_order_plus_nonintegral {m : ℝ} (h : ∃ n : ℤ, m + 1 / 2 = n) : ∀ k : ℤ, m ≠ k := by
  rintro k rfl
  obtain ⟨n, hn⟩ := h
  have hh : (1 / 2 : ℝ) = (↑(n - k) : ℝ) := by push_cast; linarith
  exact one_half_ne_int _ hh

private theorem shifted_order_minus_nonintegral {m : ℝ} (h : ∃ n : ℤ, m - 1 / 2 = n) : ∀ k : ℤ, m ≠ k := by
  rintro k rfl
  obtain ⟨n, hn⟩ := h
  have hh : (1 / 2 : ℝ) = (↑(k - n) : ℝ) := by push_cast; linarith
  exact one_half_ne_int _ hh

private theorem plus_scale_applies (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (h : (CoverageReading.real E).SourceAt plusWritten env t) :
    (CoverageReading.real E).AppliesAt plus env t := by
  have he := h.1 _ List.mem_cons_self
  have hn : ∀ k : ℤ, env "n" ≠ k := by
    have z := h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
    readScales [one_div] at z
    exact z
  have hm := h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  have hhalf : ∃ k : ℤ, env "m" + 1 / 2 = k := by
    readScales [one_div] at hm
    simpa [one_div] using hm
  have hp := scale_positive hn (shifted_order_plus_nonintegral hhalf) (h.2.self_of_nhds)
  readScales [one_div] at he hm
  refine ⟨?_, h.2⟩
  readScales [he, hm, hp, hp.ne'] at ⊢

private theorem minus_scale_applies (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ)
    (h : (CoverageReading.real E).SourceAt minusWritten env t) :
    (CoverageReading.real E).AppliesAt minus env t := by
  have he := h.1 _ List.mem_cons_self
  have hn : ∀ k : ℤ, env "n" ≠ k := by
    have z := h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
    readScales [one_div] at z
    exact z
  have hm := h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  have hhalf : ∃ k : ℤ, env "m" - 1 / 2 = k := by
    readScales [one_div] at hm
    simpa [sub_eq_add_neg, one_div] using hm
  have hp := scale_positive hn (shifted_order_minus_nonintegral hhalf) (h.2.self_of_nhds)
  readScales [one_div] at he hm
  refine ⟨?_, h.2⟩
  readScales [he, hm, hp, hp.ne'] at ⊢

/-- A fractional monomial order and a half-integral weight make the written real scale positive. -/
theorem rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants plusWritten rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten.heads [plus, plusScale] .real := by
  let env : String → ℝ := fun s => if s = "n" ∨ s = "m" then 1 / 2 else if s = "c" then 0 else 1
  refine ⟨by simp, ?_, ⟨witnessHeads, env, 1, witness_heads_admits, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · readScales [env, witnessHeads, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial,
      Heads.isPolynomialMeaning, Heads.IsPolynomialFunction, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers,
      one_half_ne_int (𝕜 := ℝ)] at ⊢
    exact ⟨⟨1, by simp⟩, ⟨1 / 2, by norm_num⟩⟩
  · have hp : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (isOpen_lt continuous_const continuous_id).mem_nhds zero_lt_one
    filter_upwards [hp] with v hv
    readScales [env, hv, witnessHeads] at ⊢
    exact Or.inl (by positivity)
  · exact fun E _ env t h => ⟨plus, by simp, plus_scale_applies E env t h⟩

/-- The negative half shift gives the same scale conclusion. -/
theorem rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants minusWritten rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten.heads [minus, minusScale] .real := by
  let env : String → ℝ := fun s => if s = "m" then -1 / 2 else if s = "n" then 1 / 2
    else if s = "c" then 0 else 1
  refine ⟨by simp, ?_, ⟨witnessHeads, env, 1, witness_heads_admits, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · readScales [env, witnessHeads, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial,
      Heads.isPolynomialMeaning, Heads.IsPolynomialFunction, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers,
      one_half_ne_int (𝕜 := ℝ)] at ⊢
    exact ⟨⟨1, by simp⟩, ⟨1 / 2, by norm_num⟩⟩
  · have hp : ∀ᶠ v : ℝ in 𝓝 1, 0 < v :=
      (isOpen_lt continuous_const continuous_id).mem_nhds zero_lt_one
    filter_upwards [hp] with v hv
    readScales [env, hv, witnessHeads] at ⊢
    exact Or.inl (by positivity)
  · exact fun E _ env t h => ⟨minus, by simp, minus_scale_applies E env t h⟩

/-- The literal fractional-order selectors give the unchanged rewrite, without any independent sign condition. -/
theorem rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten.heads plusWritten .real := by
  have h := rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_real
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten.heads, Heads.isPolynomial], fun E _ env hc t ht => ?_⟩
  have hE : E.Admits HeadSemantics.real rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads := by simp [HeadInterpretation.Admits, rubi01_02_03_06Rule019XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]
  exact (h.2 E hE env (plus_scale_applies E env t ⟨hc, ht⟩).1) t ht

/-- The literal fractional-order selectors give the unchanged rewrite, without any independent sign condition. -/
theorem rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten.heads minusWritten .real := by
  have h := rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting_holds_real
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewritingAsWritten.heads, Heads.isPolynomial], fun E _ env hc t ht => ?_⟩
  have hE : E.Admits HeadSemantics.real rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads := by simp [HeadInterpretation.Admits, rubi01_02_03_06Rule020XPowerTimesPolynomialTimesTrinomialPowerRewriting.heads]
  exact (h.2 E hE env (minus_scale_applies E env t ⟨hc, ht⟩).1) t ht

end OSR.Rubi
