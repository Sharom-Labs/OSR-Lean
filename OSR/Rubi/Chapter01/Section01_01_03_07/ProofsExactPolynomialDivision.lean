module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_07.StatedRules002To048
public import OSR.Toolkit.LinearCombinationPolynomials
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationSums

@[expose] public noncomputable section

/-! # Shifting a binomial power by exact polynomial division -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Exact polynomial division needs a polynomial numerator, nonnegative integral
binomial order, and zero remainder. -/
def rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision : CalculusRule :=
  let numerator := Expr.fn "Pq" (.args [.var "x"])
  let divisor := Expr.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))
  let remainder := Expr.bind ⟨"rubi1", "PolynomialRemainder"⟩ "x" (.args [numerator, divisor]) (.args [.var "x"])
  { rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting with
    id := "integration.rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision"
    conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [numerator]) (.args []),
      .int (.var "n"), .ge (.var "n") (.int 0),
      .pred ⟨"osr1", "identity"⟩ "x" (.args [remainder, .int 0]) (.args [])]
    description := "Shift the binomial power at nonnegative integral order and zero remainder" }

def rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads : List HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder, Heads.identicallyEqual]

theorem rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.conditions rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.body rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.result rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision, rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨⟨s1, h1⟩, ⟨k, hk⟩, hk0, ⟨_, h2⟩⟩ := hc
  obtain ⟨_, hx, hD⟩ := hF
  obtain ⟨K, hn⟩ : ∃ K : ℕ, n = K := by
    rcases hk0 with h | h
    · obtain ⟨K, _, hK⟩ := L.exists_pos_nat_eq_of_int_pos k hk h
      exact ⟨K, hK⟩
    · exact ⟨0, by simpa using h⟩
  have e1 : I.toInt? n = some (K : ℤ) := toInt_nat I K hn
  have e2 := (L.pow_eq_of_zpow_eq (v := x) (e := n) K (L.pow.ne_zero _ _ hx)
    (by rw [hn]; push_cast; rfl) (zpow_natCast x K)).2
  simp only [e1, zpow_natCast] at h2 ⊢
  rw [e2] at hD ⊢
  have q := poly_quotient_mul hP hQ hR hI
    (g := ⟨fun v => a + b * v ^ K, fun v => ∃ j, some (K : ℤ) = some j ∧ (j < 0 → ¬v = 0)⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ⟨.C a + .C b * .X ^ K, fun v => ⟨natural_power_definedness_condition K v, by simp⟩⟩
    ⟨x, L.pow.ne_zero _ _ hD⟩ x
  dsimp only [Heads.polynomialQuotient] at q
  have p1 := L.shift (e := p + 1) 1 1 hD rfl (by push_cast; ring) rfl
  rw [p1.2, zpow_one, zpow_one]
  refine ⟨⟨⟨⟨s1, x, natural_power_definedness_condition K x⟩, q.1⟩, hx, p1.1⟩, ?_⟩
  linear_combination P.pow (a + b * x ^ K) p * q.2

theorem rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl)⟩

theorem rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl)⟩

def binomialExactDivisionSample (s : String) : ℝ :=
  if s = "b" then 1 else 0

/-- The constant polynomial 1 divided by the order-zero binomial 1. -/
theorem rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision_instance :
    let r := rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads ∧
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) binomialExactDivisionSample c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update binomialExactDivisionSample "x" 1) r.body := by
  let r := rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision
  obtain ⟨E₀, h₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision_holds_real.1
  let E : HeadInterpretation ℝ := { E₀ with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads := by
    intro h hh m hm
    have h₀ := h₀ h hh m hm
    cases m <;> exact h₀
  have hP := hE Heads.isPolynomial (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl
  have hR := hE Heads.polynomialRemainder (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl
  have hI := hE Heads.identicallyEqual (by simp [rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision.heads]) _ rfl
  have hzero : (FieldInterpretation.real.withHeadInterpretation E).toInt? 0 = some 0 :=
    ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by norm_num)
  refine ⟨E, hE, ?_, ?_⟩
  · simp only [r, rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    simp [ConditionHoldsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers,
      eval, evalArguments, Defined, DefinedArguments, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, DefinedWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
      binomialExactDivisionSample, hzero, Expr.closed]
    rw [show (FieldInterpretation.real.withHeadInterpretation E).ext = E from rfl]
    let one : PartialFunction ℝ := ⟨fun _ => 1, fun _ => True⟩
    have hpoly : Heads.IsPolynomialFunction one := ⟨1, fun v => ⟨trivial, by simp [one]⟩⟩
    have hd (v : ℝ) : E.bindDefined Heads.polynomialRemainder.sym [one, one] [v] :=
      (hR.2 _ _).2 ⟨hpoly, hpoly, by
        rw [Heads.polynomialOfFunction_eq (p := 1) fun v => by simp [one]]
        exact one_ne_zero⟩
    refine ⟨⟨⟨0, trivial⟩, (hP _ _).2 hpoly⟩, ⟨⟨0, trivial⟩, ⟨0, hd 0⟩⟩, (hI _ _).2 ?_⟩
    intro v
    refine ⟨⟨⟨0, trivial⟩, hd v⟩, trivial, ?_⟩
    change E.bind Heads.polynomialRemainder.sym [one.val, one.val] [v] = 0
    rw [hR.1]
    simp [Heads.polynomialRemainderMeaning]
  · simp [r, rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewritingExactPolynomialDivision,
      rubi01_01_03_07Rule004PolynomialTimesBinomialPowerRewriting, DefinedWithPowers, evalWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, binomialExactDivisionSample,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, E, PowerExtension.realWithHeads]

end OSR.Rubi
