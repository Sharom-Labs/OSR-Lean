module

public import OSR.Rubi.Chapter01.Section01_02_01_07.StatedRules001To032
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.AffineQuadraticResonance
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.PolynomialQuadraticOrderSplitting
import OSR.Toolkit.UndefinedWrittenResult
public import OSR.Toolkit.VariantCoverage

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false

/-! # Polynomial division by the slope-scaled cofactor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace WrittenWeightedDivision

abbrev shiftedOrder := Expr.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))
abbrev slopeDivisor := AffineQuadraticResonance.secondFactor

end WrittenWeightedDivision

open WrittenWeightedDivision

/-- Restore the written order tests and leave the original division heads unchanged. -/
def rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction with
    id := rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
      .int shiftedOrder, .gt (.int 0) shiftedOrder, .gt (.var "m") (.int 0),
      .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)] }

noncomputable def rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads : List HeadSemantics := rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads

/-- Divide the polynomial by `be−cd+cex` instead of the intercept-scaled cofactor. -/
def rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision : CalculusRule :=
  { rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten with
    id := rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.id ++ "BySlopeDivision"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), slopeDivisor]) (.args [(.var "x")])) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "e") (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .add (.var "p") (.int 1)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "e") (.int 2)) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), slopeDivisor]) (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")])), slopeDivisor]) (.args [(.var "x")]))) (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2))))))] }

noncomputable def rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads : List HeadSemantics := rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.conditions rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.body rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.result rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction,
    shiftedOrder, slopeDivisor, AffineQuadraticResonance.secondFactor, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨_, h1⟩, c1, c4, ⟨k, hk⟩, _, _, c2, _, cnc, _⟩ := hc
  have c3 : p + 1 ≠ 0 := by
    intro hp
    have hz : ((2*k : ℤ) : 𝕜) = -1 := by
      push_cast
      have htwo : (2 : 𝕜) ≠ 0 := by norm_num
      linear_combination -2 * hk + 2 * hp
    have hi : 2*k = -1 := by exact_mod_cast hz
    omega
  obtain ⟨⟨H1, hf0⟩, H2⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H2n := L.pow.ne_zero _ _ H2
  have ha : a = d * (b * e - c * d) / e ^ 2 := by
    field_simp
    linear_combination c1
  have hnz : ∃ v, b*e + -1*c*d + c*e*v ≠ 0 := by
    by_contra h
    push Not at h
    have hce : c*e = 0 := by linear_combination h 1 - h 0
    exact mul_ne_zero cnc c2 hce
  have hf := (hP _ _).1 h1
  have hdf := fun v => (hf.choose_spec v).1
  obtain ⟨q, r, hq, hr, hv⟩ := polynomial_quotient_by_linear_with_remainder hQ hR hf (b*e + -1*c*d) (c*e)
      (g := ⟨fun v => b*e + -1*c*d + c*e*v, fun _ => True⟩) (fun v => ⟨trivial, by ring⟩) hnz
  dsimp only [Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialCoefficient] at hq hr hv hdf
  have p1 := L.shift (v := d + e * x) (e := m + -1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p2 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2))) (1) ((1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p3 := L.shift (v := a + b * x + c * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b * x + c * x ^ 2) p) (1) ((0)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p4 := L.shift (v := d + e * x) (e := m + -1 * 1) (r := P.pow (d + e * x) m * ((d + e * x)⁻¹)) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p5 := L.shift (v := d + e * x) (e := m + -1 * 1 + -1) (r := P.pow (d + e * x) m * (((d + e * x) ^ 2)⁻¹)) (1) ((-2)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p6 := L.shift (v := a + b * x + c * x ^ 2) (e := p + -1) (r := P.pow (a + b * x + c * x ^ 2) p * ((a + b * x + c * x ^ 2)⁻¹)) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hq, hr, mul_ne_zero_iff, mul_eq_zero]
  simp only [hv x, hdf, hq, hr, p1, p2, p3, p4, p5, p6, H1, H2, c1, c2, c3, c4, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (d + e * x) m = X0, P.pow (a + b * x + c * x ^ 2) p = X1 at *
  generalize q x = Q at *
  obtain ⟨T, rfl⟩ : ∃ T, b = (T + 2 * c * d) / e := ⟨b * e - 2 * c * d, by field_simp; ring⟩
  have hT : T ≠ 0 := by
    rintro rfl
    apply c4
    rw [ha]
    field_simp
    ring
  have hD : ((T + 2 * c * d) / e) ^ 2 + -1 * 4 * a * c = T ^ 2 / e ^ 2 := by
    rw [ha]
    field_simp
    ring
  simp only [hD]
  subst ha
  field_simp
  ring

theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialQuotient (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)
      (hE Heads.polynomialRemainder (by simp [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads]) _ rfl)⟩

open OSR.FractionalPower.RealCounterexample

private def divisionSample {K : Type} [Field K] (s : String) : K :=
  if s = "a" ∨ s = "d" then 0 else if s = "p" then -(3/2) else 1

private def divisionModel (K : Type) [Field K] : HeadInterpretation K :=
  { HeadInterpretation.ofList [(Heads.isPolynomial.sym, Heads.isPolynomialMeaning),
      (Heads.polynomialQuotient.sym, Heads.polynomialQuotientMeaning),
      (Heads.polynomialRemainder.sym, Heads.polynomialRemainderMeaning)] with
    fn := fun _ _ => 1
    fnDefined := fun _ _ => True }

private theorem zero_divisor_polynomial {K : Type} [Field K] [Infinite K] :
    Heads.polynomialOfFunction (fun _ : K => 0) = 0 :=
  Heads.polynomialOfFunction_eq (fun t => by simp)

private theorem divisionModel_admits_real : (divisionModel ℝ).Admits HeadSemantics.real rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads := by
  intro k hk m hm
  simp only [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> obtain rfl := Option.some.inj hm <;>
    simp [divisionModel, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning,
      Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.polynomialQuotient, Heads.polynomialQuotientMeaning,
      Heads.polynomialRemainder, Heads.polynomialRemainderMeaning]

local macro "read_division_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction,
    shiftedOrder, divisionSample, divisionModel, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial,
    Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialQuotientMeaning, Heads.polynomialRemainderMeaning,
    Heads.PolynomialDivisionDomain, zero_divisor_polynomial, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    DefinedSomewhere, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArguments,
    Function.update, intValue?_eq_some_iff, Expr.args, $ts,*])

private theorem division_source_real :
    (CoverageReading.real (divisionModel ℝ)).SourceAt rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten divisionSample 1 := by
  constructor
  · read_division_real []
    exact ⟨1, fun t => by read_division_real []⟩
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  have hq := add_pos_of_pos_of_nonneg ht (sq_nonneg t)
  read_division_real [ht, hq, ht.ne', hq.ne']
  exact .inl ht

/-- At the regular source point `1`, the polynomial divisor `ae+cdx` is identically zero. -/
theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten .real := by
  intro h
  have h' := h.2 (divisionModel ℝ) divisionModel_admits_real
  apply not_holdsOnDomain_of_reduction_residual_undefined
    (r := rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten) rfl divisionSample 1 division_source_real.1 division_source_real.2
    _ (List.mem_cons_self ..) ?_ h'
  read_division_real []

/-- The slope-scaled cofactor needs no extra source conditions. -/
theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision] .real := by
  refine ⟨by simp, ?_, ⟨_, divisionSample, 1, divisionModel_admits_real, division_source_real⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision, by simp, h.1, h.2⟩

private theorem divisionModel_admits_complex : (divisionModel ℂ).Admits HeadSemantics.complex rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads := by
  intro k hk m hm
  simp only [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction.heads, List.mem_cons,
    List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;> obtain rfl := Option.some.inj hm <;>
    simp [divisionModel, HeadInterpretation.GivesMeaning, HeadInterpretation.ofList, lookupMeaning,
      Heads.isPolynomial, Heads.isPolynomialMeaning, Heads.polynomialQuotient, Heads.polynomialQuotientMeaning,
      Heads.polynomialRemainder, Heads.polynomialRemainderMeaning]

local macro "read_division_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| complex_defined [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten, rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReduction,
    shiftedOrder, divisionSample, divisionModel, CoverageReading.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, HeadInterpretation.ofList, lookupMeaning, Heads.isPolynomial,
    Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.polynomialQuotientMeaning, Heads.polynomialRemainderMeaning,
    Heads.PolynomialDivisionDomain, zero_divisor_polynomial, Heads.isPolynomialMeaning, Heads.IsPolynomialFunction,
    DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    HaveValuesSomewhereOffCuts, ArgumentsHaveValuesOffCuts, DefinedSomewhere, evalBodiesAsFunctions, eval, Defined, DefinedArguments, evalArguments,
    Function.update, intValue?_eq_some_iff, Expr.args, $ts,*])

private theorem division_source_complex :
    (CoverageReading.complex (divisionModel ℂ)).SourceAt rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten divisionSample 1 := by
  constructor
  · read_division_complex []
    exact ⟨1, fun t => by read_division_complex []⟩
  have ht : ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
  have hq : ∀ᶠ t : ℂ in 𝓝 1, t+t^2 ∈ Complex.slitPlane :=
    (show ContinuousAt (fun t : ℂ => t+t^2) 1 by fun_prop).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  filter_upwards [ht, hq] with t h₁ h₂
  read_division_complex [h₁, h₂, Complex.slitPlane_ne_zero h₁, Complex.slitPlane_ne_zero h₂]

/-- At the regular source point `1`, the polynomial divisor `ae+cdx` is identically zero. -/
theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten .complex := by
  intro h
  have h' := holdsOnDomain_body_of_holdsForAllExponentsWithHeads h ⟨rfl, rfl⟩ divisionModel_admits_complex
  apply not_holdsOnDomain_of_reduction_residual_undefined
    (r := rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten) rfl divisionSample 1 division_source_complex.1 division_source_complex.2
    _ (List.mem_cons_self ..) ?_ h'
  read_division_complex []

/-- The slope-scaled cofactor needs no extra source conditions. -/
theorem rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionAsWritten.heads [rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision] .complex := by
  refine ⟨by simp, ?_, ⟨_, divisionSample, 1, divisionModel_admits_complex, division_source_complex⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨rubi01_02_01_07Rule011LinearPowerTimesPolynomialTimesQuadraticPowerReductionBySlopeDivision, by simp, h.1, h.2⟩

end OSR.Rubi
