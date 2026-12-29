module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedPolynomialReductions
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! # Rubi section 1.1.4.4: polynomial reduction on a positive coordinate -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

/-- A nonintegral `n` puts the source on `x > 0`. With a positive scale
`c`, all the powers used to lower the polynomial degree can be split. -/
def rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate : CalculusRule :=
  { rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected with
    id := "integration.rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate"
    legacyId := rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected.legacyId
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0),
      .nint (.var "n"), .gt (.var "c") (.int 0)] }

def rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.heads : List HeadSemantics := rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected.heads

private theorem rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate_holds_of_laws (E : HeadInterpretation ℝ)
    (hP : E.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : E.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : E.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.conditions rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.body rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.result rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.integrals := by
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds (derivative% rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate, rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, conditionHoldsWithPowers_pred, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, DefinedSomewhereWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, IsDifferentiableTerm, List.map_cons,
    List.map_nil, toInt_ofNat, toInt_one_eq_some,
    toInt_neg_one, exists_eq_left', Option.some.injEq, Int.reduceLT, exists_const] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "j" = j, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, c1, c2, ⟨⟨_, e0⟩, c3⟩, hn, hcpos⟩ := hc
  obtain ⟨⟨H1, hf0⟩, ⟨⟨H2, H3⟩, H4⟩⟩ := hF
  have H1n := L.pow.ne_zero _ _ H1
  have H1v := L.pow_ne H1
  have H1l := left_ne_zero_of_mul H1n
  have H1r := right_ne_zero_of_mul H1n
  have H4n := L.pow.ne_zero _ _ H4
  have H4v := L.pow_ne H4
  have H2n := L.pow.ne_zero _ _ H2
  have H2v := L.pow_ne H2
  have H3n := L.pow.ne_zero _ _ H3
  have H3v := L.pow_ne H3
  have hf := (hP _ _).1 h1
  have hdf : ∀ v, E.fnDefined "Pq" [v] := fun v => (hf.choose_spec v).1
  obtain ⟨N, K, hN, hK⟩ := degree_and_leading hC hX hf e0
  dsimp only [Heads.polynomialCoefficient, Heads.polynomialDegree] at hN hK
  change ¬m + E.bind ⟨"rubi1", "Expon"⟩ _ [] + n * p + 1 = 0 at c3
  simp only [hN, hK] at c3
  change 0 < c at hcpos
  have hx : 0 < x := H3.resolve_right (fun h => hn h.2)
  have hcx := mul_pos hcpos hx
  have defined {u e : ℝ} (h : 0 < u) : P.powDefined u e := .inl h
  have shift (u e f : ℝ) (hu : 0 < u) : P.pow u (e + f) = P.pow u e * P.pow u f :=
    Real.rpow_add hu e f
  have scale (u v e : ℝ) (hu : 0 < u) (hv : 0 < v) : P.pow (u*v) e = P.pow u e * P.pow v e :=
    Real.mul_rpow hu.le hv.le
  have inverse (u e : ℝ) (hu : 0 < u) : P.pow u (-e) = (P.pow u e)⁻¹ := Real.rpow_neg hu.le e
  have p2 := L.shift (v := c * x) (e := m + -1) (r := P.pow (c * x) m * ((c * x))⁻¹) (1) ((-1)) H1 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H1n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul]; rfl)
  have p3 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + -1) (r := P.pow (a * P.pow x j + b * P.pow x n) p * ((a * P.pow x j + b * P.pow x n))⁻¹) (1) ((-1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul]; rfl)
  have p4 := L.shift (v := x) (e := j + -1) (r := P.pow (x) j * ((x))⁻¹) (1) ((-1)) H2 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H2n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul]; rfl)
  have p5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H3 (by ring)
    (by push_cast; ring) (by simp [P])
  have p6 : P.powDefined (c * x) (m + (N : ℝ) + -1 * n + 1) ∧
      P.pow (c * x) (m + (N : ℝ) + -1 * n + 1) = P.pow (c * x) m * ((c * x) ^ (N : ℤ) * (P.pow (c * x) n)⁻¹ * (c * x)) := by
    refine ⟨defined hcx, ?_⟩
    rw [show m + (N : ℝ) + -1 * n + 1 = m + ((N : ℝ) + (-n + 1)) by ring,
      shift _ _ _ hcx, shift _ _ _ hcx, shift _ _ _ hcx, inverse _ _ hcx]
    change _ * ((c * x) ^ (N : ℝ) * (_ * (c * x) ^ (1 : ℝ))) = _
    rw [Real.rpow_natCast, Real.rpow_one, zpow_natCast]
    ring

  have p7 : P.powDefined (c * x) (m + (N : ℝ) + -1 * n + 1 + -1) ∧
      P.pow (c * x) (m + (N : ℝ) + -1 * n + 1 + -1) = P.pow (c * x) m * ((c * x) ^ (N : ℤ) * (P.pow (c * x) n)⁻¹) := by
    refine ⟨defined hcx, ?_⟩
    rw [show m + (N : ℝ) + -1 * n + 1 + -1 = m + ((N : ℝ) + (-n)) by ring,
      shift _ _ _ hcx, shift _ _ _ hcx, inverse _ _ hcx]
    change _ * ((c * x) ^ (N : ℝ) * _) = _
    rw [Real.rpow_natCast, zpow_natCast]
  have p8 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1) (r := P.pow (a * P.pow x j + b * P.pow x n) p * (a * P.pow x j + b * P.pow x n)) (1) ((1)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul]; rfl)
  have p9 := L.shift (v := a * P.pow x j + b * P.pow x n) (e := p + 1 + -1) (r := P.pow (a * P.pow x j + b * P.pow x n) p) (1) ((0)) H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_add₀ H4n, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul]; rfl)
  have p10 : P.powDefined c ((N : ℝ) + -1 * n + 1) ∧
      P.pow c ((N : ℝ) + -1 * n + 1) = c ^ (N : ℤ) * (P.pow c n)⁻¹ * c := by
    refine ⟨defined hcpos, ?_⟩
    rw [show (N : ℝ) + -1 * n + 1 = (N : ℝ) + (-n + 1) by ring,
      shift _ _ _ hcpos, shift _ _ _ hcpos, inverse _ _ hcpos]
    change c ^ (N : ℝ) * (_ * c ^ (1 : ℝ)) = _
    rw [Real.rpow_natCast, Real.rpow_one, zpow_natCast]
    ring

  have p11 := L.pow_eq_of_zpow_eq (v := x) (e := (N : ℝ)) (r := (x) ^ ((N : ℤ))) ((N : ℤ)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p12 := L.pow_eq_of_zpow_eq (v := x) (e := (N : ℝ) + -1) (r := ((x) ^ ((N : ℤ)) * ((x))⁻¹)) ((N : ℤ) + (-1)) H1r
      (by push_cast; ring) (by simp only [zpow_add₀ H1r, zpow_zero, zpow_one, zpow_neg_one, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have p13 : P.powDefined x ((N : ℝ) + -1 * n + j) ∧
      P.pow x ((N : ℝ) + -1 * n + j) = P.pow x j * (x ^ (N : ℤ) * (P.pow x n)⁻¹) := by
    refine ⟨defined hx, ?_⟩
    rw [show (N : ℝ) + -1 * n + j = j + ((N : ℝ) + (-n)) by ring,
      shift _ _ _ hx, shift _ _ _ hx, inverse _ _ hx]
    change _ * (x ^ (N : ℝ) * _) = _
    rw [Real.rpow_natCast, zpow_natCast]
  have p14 : P.powDefined x ((N : ℝ) + -1 * n + j + -1) ∧
      P.pow x ((N : ℝ) + -1 * n + j + -1) = P.pow x j * (x ^ (N : ℤ) * (P.pow x n)⁻¹ * x⁻¹) := by
    refine ⟨defined hx, ?_⟩
    rw [shift _ _ _ hx, p13.2, L.pow.pow_neg_one]
    ring
  dsimp only [FieldInterpretation.withHeadInterpretation] at *
  simp only [hN, hK, mul_ne_zero_iff, mul_eq_zero]
  have m0 := mul_zpow c x ((N : ℤ))
  have m1 := scale c x n hcpos hx
  have z0 := L.pow.ne_zero _ _ H3
  have z1 := zpow_ne_zero ((N : ℤ)) H1l
  have z2 := zpow_ne_zero ((N : ℤ)) H2n
  have z3 : (PowerExtension.realWithHeads E).pow c n ≠ 0 := L.pow_ne (defined (e := n) hcpos)
  dsimp only [P] at *
  simp only [hdf, hN, hK, L.pow.pow_two, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, m0, m1, z0, z1, z2, z3, H1, H4, H2, H3, H1v, H2v, H4v, H1n, H4n, H2n, H3n, c1, c2, c3, not_or, exists_const, and_self, true_and,
    and_true, or_self, not_false_eq_true, implies_true, iff_self, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, or_false, false_or, mul_eq_zero, mul_ne_zero_iff,
    pow_eq_zero_iff, true_or, or_true, neg_eq_zero]
  generalize P.pow (a * P.pow x j + b * P.pow x n) p = X0 at *
  generalize P.pow (c * x) m = X1 at *
  generalize P.pow (x) j = X2 at *
  generalize P.pow x n = Z0 at *
  generalize (c) ^ ((N : ℤ)) = Z1 at *
  generalize (x) ^ ((N : ℤ)) = Z2 at *
  generalize P.pow c n = Z3 at *
  generalize E.fn "Pq" [x] = Q at *
  generalize eT0 : a * P.pow x j + b * P.pow x n = Y0 at *
  generalize eD0 : m + (N : ℝ) + n * p + 1 = D0 at *
  field_simp
  subst eT0 eD0
  ring

theorem rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.heads rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.heads, rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate_holds_of_laws E
      (hE Heads.isPolynomial (by simp [rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.heads, rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.heads, rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.heads, rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected.heads]) _ rfl)⟩

/-- A constant polynomial gives a defined source at nonintegral binomial order. -/
theorem rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun _ _ => 1, fnDefined := fun _ _ => True, pred := fun _ _ _ => True,
      bindDefined := fun _ _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "n" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate.body := by
  norm_num [rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrectedOnPositiveCoordinate, rubi01_01_04_04Rule006XPowerTimesPolynomialTimesPowerOfXPowerSumReductionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, DefinedSomewhereWithPowers, DefinedSomewhere,
    evalBodiesAsFunctionsWithPowers, Defined, DefinedArguments, evalArguments, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, HeadInterpretation.none,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, intValue?_eq_some_iff]
  intro z hz
  have h : (z : ℝ) * 2 = 1 := by linarith
  have h' : z * 2 = 1 := by exact_mod_cast h
  omega

end OSR.Rubi
