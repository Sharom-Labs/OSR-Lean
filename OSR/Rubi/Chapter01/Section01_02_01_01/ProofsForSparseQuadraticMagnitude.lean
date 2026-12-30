module

public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedLocallyConstantFactor
public import OSR.Toolkit.GeneralRoot
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Normalizing real sparse quadratic powers without a sign guard

Use the sum of the coefficient magnitudes as the scale. This is positive
on every nonempty source domain, including the two monomial degeneracies.
The normalized polynomial has the same sign as the written base; no
fractional power of a negative normalization constant is introduced.
-/
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace SparseQuadraticMagnitude

abbrev b := Expr.var "b"
abbrev c := Expr.var "c"
abbrev p := Expr.var "p"
abbrev x := Expr.var "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev absE := Expr.app1 .abs
abbrev inv (e : Expr) := Expr.pow e (.int (-1))
abbrev squareExpr (e : Expr) := Expr.pow e (.int 2)
abbrev q (u v : Expr) := add (mul u x) (mul v (squareExpr x))
abbrev scale := add (absE b) (absE c)
abbrev normalizedResidual := Expr.pow (q (mul b (inv scale)) (mul c (inv scale))) p
abbrev result := mul (.pow scale p) (.var "I1")

/-- The base being defined implies that at least one coefficient is nonzero. -/
theorem positive_scale {b c x p : ℝ} (h : PowerExtension.real.powDefined (b*x+c*x^2) p) :
    0 < |b|+|c| := by
  by_contra! hn
  have hb := abs_nonneg b
  have hc := abs_nonneg c
  have eb : b = 0 := abs_eq_zero.mp (by linarith)
  have ec : c = 0 := abs_eq_zero.mp (by linarith)
  exact InterpretationLaws.real.pow.ne_zero _ _ h (by simp [eb, ec])

/-- Rescaling any real powered base by a positive factor preserves its
    domain even at integer orders on the negative half-line. -/
theorem normalize {u s p : ℝ} (h : PowerExtension.real.powDefined u p) (hs : 0 < s) :
    PowerExtension.real.powDefined (u*s⁻¹) p ∧
    s ^ p * (u*s⁻¹) ^ p = u ^ p := by
  have e : u = s * (u*s⁻¹) := by field_simp
  refine ⟨powDefined_of_mul_of_int_or_pos_real (E := HeadInterpretation.none) h (.inr hs) e, ?_⟩
  have cases : 0 < u ∨ (u ≠ 0 ∧ ∃ z : ℤ, p = z) := h
  rcases cases with hu | ⟨_, z, rfl⟩
  · rw [← Real.mul_rpow hs.le (mul_nonneg hu.le (inv_nonneg.mpr hs.le)), ← e]
  · simp only [Real.rpow_intCast, ← mul_zpow, ← e]

end SparseQuadraticMagnitude

open SparseQuadraticMagnitude

/-- The alternative uses the original body, not its absolute value. -/
def rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude : CalculusRule := { rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting with
  id := rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.id ++ "ByRealMagnitude"
  conditions := []
  result := result
  integrals := [("I1", normalizedResidual)]
  offCutComplex := [] }

/-- Real coverage needs no parameter hypotheses beyond source definedness. -/
theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude_holds_real : rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude.HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env _ t ht => ?_
  have hsrc : PowerExtension.real.powDefined (env "b"*t+env "c"*t^2) (env "p") := by
    simpa [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting, TermIsDefined, Expr.closed, exprValue] using ht
  let s := |env "b"|+|env "c"|
  have hs : 0 < s := positive_scale hsrc
  have he : env "b"*s⁻¹*t + env "c"*s⁻¹*t^2 = (env "b"*t+env "c"*t^2)*s⁻¹ := by ring
  obtain ⟨hd, hv⟩ := SparseQuadraticMagnitude.normalize hsrc hs
  rw [← he] at hd hv
  have hsPow : PowerExtension.real.powDefined s (env "p") := .inl hs
  refine ⟨?_, ?_, ?_⟩
  · simp [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude, AllIntegrandsDefined, normalizedResidual, q, scale, b, c, p, x, add, mul, absE, inv, squareExpr,
      TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real, s, hs.ne', hd]
  · simpa [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude, result, scale, b, c, p, add, absE, mul, TermIsDefined,
      exprValue, Expr.closed, assignmentWithIntegrals, FieldInterpretation.real, s] using hsPow
  · simpa [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting, result, normalizedResidual, q,
      scale, b, c, p, x, add, absE, mul, inv, squareExpr, assignmentWithIntegrals, exprValue,
      FieldInterpretation.real, Toolkit.real_pow_eq, s] using hv

/-- For `b=c=1` and order `1/3`, the written residual is negative
    throughout an open source neighborhood. This is a branch-domain
    failure, not an isolated point or a vanishing coefficient. -/
private theorem printed_residual_negative : ∀ᶠ t : ℝ in 𝓝 1,
    PowerExtension.real.powDefined (1*t+1*t^2) (1/3) ∧ -t-t^2 < 0 := by
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hp : 0 < t+t^2 := add_pos_of_pos_of_nonneg ht (sq_nonneg _)
  constructor
  · exact .inl (by simpa only [one_mul] using hp)
  · linarith

/-- Restore the exact fractional order selector, including its upper bound. -/
def rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted : CalculusRule := { rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting with
  id := rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting.id ++ "AsPrinted"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:13"
  conditions := [.rat p, .ge (denominatorHeadExpression p) (.int 3),
    .ge (.int 4) (denominatorHeadExpression p)]
  offCutComplex := [] }

noncomputable def rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.heads : List HeadSemantics := [Heads.denominator]

abbrev sparseQuadraticWitness : String → ℝ := fun k => if k = "p" then ((1/3 : ℚ) : ℝ) else 1

private theorem third_den : (1/3 : ℚ).den = 3 := by
  rw [Rat.div_def']
  rfl

private theorem sample_nint : ¬ ∃ z : ℤ, ((1/3 : ℚ) : ℝ) = z := by
  rintro ⟨z, hz⟩
  have hz' : ((1/3 : ℚ) : ℝ) = ((z : ℚ) : ℝ) := by simpa only [Rat.cast_intCast] using hz
  have eq : (1/3 : ℚ) = (z : ℚ) := Rat.cast_injective hz'
  have hn := congrArg Rat.den eq
  rw [Rat.den_intCast] at hn
  exact (by simp [third_den] : ¬ (1/3 : ℚ).den = 1) hn

/-- The written selectors are satisfied with their registered denominator semantics. -/
theorem written_witness (E : HeadInterpretation ℝ) (hE : E.Admits HeadSemantics.real rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.heads) :
    (CoverageReading.real E).SourceAt rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted sparseQuadraticWitness 1 := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have denom : DenominatorHeadHasItsMeaning I :=
    hE Heads.denominator (by simp [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.heads]) _ rfl
  obtain ⟨hd, hv⟩ := denom.denominator_eval (P := P) (A := sparseQuadraticWitness) (e := p)
    (q := (1/3 : ℚ)) trivial rfl
  have hv3 : evalWithPowers I P sparseQuadraticWitness (denominatorHeadExpression p) = 3 := by
    rw [hv, third_den]; norm_num
  constructor
  · intro k hk
    simp only [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨trivial, 1/3, rfl⟩
    · exact ⟨hd, trivial, Or.inr hv3⟩
    · refine ⟨trivial, hd, Or.inl ?_⟩
      change evalWithPowers I P sparseQuadraticWitness (denominatorHeadExpression p) < 4
      rw [hv3]; norm_num
  · filter_upwards [printed_residual_negative] with t ht
    apply ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simpa [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting, sparseQuadraticWitness,
      TermIsDefined, exprValue, Expr.closed, PowerExtension.realWithHeads, PowerExtension.real] using ht.1

/-- The printed recurrence fails with both coefficients nonzero. -/
theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted_not_holds_real : ¬ rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.heads h.1
  obtain ⟨hc, hF⟩ := written_witness E hE
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted) rfl sparseQuadraticWitness 1 hc hF
    _ (List.mem_cons_self ..) ?_ (h.2 E hE)
  intro hg
  have ht := ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hg
  have hp : 0 < (-2 : ℝ) ∨ (-2 : ℝ) ≠ 0 ∧ ∃ z : ℤ, ((1/3 : ℚ) : ℝ) = z := by
    norm_num [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted, rubi01_02_01_01UnreleasedRule013QuadraticPowerRewriting, sparseQuadraticWitness,
      TermIsDefined, exprValue, Expr.closed, PowerExtension.realWithHeads] at ht ⊢; tauto
  exact hp.elim (fun h' => (by norm_num : ¬ 0 < (-2 : ℝ)) h') (fun h' => sample_nint h'.2)

/-- The single normalized real recurrence covers all written source points. -/
theorem rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted_covered_by_variants_real : CalculusRule.CoveredByVariants rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.heads [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro r hr
    rw [List.mem_singleton] at hr
    subst r
    exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.heads
      (by simp [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingAsPrinted.heads, AllHeadsHaveMeaning, Heads.denominator])
    exact ⟨E, sparseQuadraticWitness, 1, hE, written_witness E hE⟩
  · intro E _ env t ht
    refine ⟨rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude, List.mem_cons_self, ?_⟩
    exact ⟨by simp [rubi01_02_01_01UnreleasedRule013QuadraticPowerRewritingByRealMagnitude], ht.2⟩

/-- The alternative uses the original body, not its absolute value. -/
def rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude : CalculusRule := { rubi01_02_01_01Rule021QuadraticPowerRewriting with
  id := rubi01_02_01_01Rule021QuadraticPowerRewriting.id ++ "ByRealMagnitude"
  conditions := []
  result := result
  integrals := [("I1", normalizedResidual)]
  offCutComplex := [] }

/-- Real coverage needs no parameter hypotheses beyond source definedness. -/
theorem rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude_holds_real : rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude.HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env _ t ht => ?_
  have hsrc : PowerExtension.real.powDefined (env "b"*t+env "c"*t^2) (env "p") := by
    simpa [rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude, rubi01_02_01_01Rule021QuadraticPowerRewriting, TermIsDefined, Expr.closed, exprValue] using ht
  let s := |env "b"|+|env "c"|
  have hs : 0 < s := positive_scale hsrc
  have he : env "b"*s⁻¹*t + env "c"*s⁻¹*t^2 = (env "b"*t+env "c"*t^2)*s⁻¹ := by ring
  obtain ⟨hd, hv⟩ := SparseQuadraticMagnitude.normalize hsrc hs
  rw [← he] at hd hv
  have hsPow : PowerExtension.real.powDefined s (env "p") := .inl hs
  refine ⟨?_, ?_, ?_⟩
  · simp [rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude, AllIntegrandsDefined, normalizedResidual, q, scale, b, c, p, x, add, mul, absE, inv, squareExpr,
      TermIsDefined, exprValue, Expr.closed, FieldInterpretation.real, s, hs.ne', hd]
  · simpa [rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude, result, scale, b, c, p, add, absE, mul, TermIsDefined,
      exprValue, Expr.closed, assignmentWithIntegrals, FieldInterpretation.real, s] using hsPow
  · simpa [rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude, rubi01_02_01_01Rule021QuadraticPowerRewriting, result, normalizedResidual, q,
      scale, b, c, p, x, add, absE, mul, inv, squareExpr, assignmentWithIntegrals, exprValue,
      FieldInterpretation.real, Toolkit.real_pow_eq, s] using hv

/-- The release selector is the integer test on either multiple of the order. -/
def rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_01Rule021QuadraticPowerRewriting with
    id := rubi01_02_01_01Rule021QuadraticPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:21"
    conditions := [.or (.int (mul (.int 4) p)) (.int (mul (.int 3) p))] }

private theorem release_witness (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted sparseQuadraticWitness 1 := by
  constructor
  · intro k hk
    simp [rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted] at hk
    subst k
    right
    refine ⟨⟨trivial, trivial⟩, 1, ?_⟩
    norm_num [evalWithPowers, p, mul, sparseQuadraticWitness]
  · filter_upwards [printed_residual_negative] with t ht
    apply ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simpa [rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted, rubi01_02_01_01Rule021QuadraticPowerRewriting, sparseQuadraticWitness,
      TermIsDefined, exprValue, Expr.closed, PowerExtension.realWithHeads, PowerExtension.real] using ht.1

/-- The release selector also allows the noninteger order at the same negative residual. -/
noncomputable def rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual raises a negative base to the nonintegral order at a regular real source point. -/
theorem rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := .none
  obtain ⟨hc, hF⟩ := release_witness E
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted)
    rfl sparseQuadraticWitness 1 hc hF _ (List.mem_cons_self ..) ?_ (h.2 E (by simp [HeadInterpretation.Admits, rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted.heads]))
  intro hg
  have ht := ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hg
  have hp : 0 < (-2 : ℝ) ∨ (-2 : ℝ) ≠ 0 ∧ ∃ z : ℤ, ((1/3 : ℚ) : ℝ) = z := by
    norm_num [rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted, rubi01_02_01_01Rule021QuadraticPowerRewriting, sparseQuadraticWitness,
      TermIsDefined, exprValue, Expr.closed, PowerExtension.realWithHeads] at ht ⊢; tauto
  exact hp.elim (fun h' => (by norm_num : ¬ 0 < (-2 : ℝ)) h') (fun h' => sample_nint h'.2)

/-- The positive normalization covers every real source point of the release rule. -/
theorem rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_01Rule021QuadraticPowerRewritingAsPrinted [] [rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude] .real := by
  refine ⟨by simp, ?_, ⟨.none, sparseQuadraticWitness, 1, by simp [HeadInterpretation.Admits], release_witness .none⟩, ?_⟩
  · intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    exact ⟨_, List.mem_cons_self, by simp [rubi01_02_01_01Rule021QuadraticPowerRewritingByRealMagnitude], ht.2⟩

end OSR.Rubi
