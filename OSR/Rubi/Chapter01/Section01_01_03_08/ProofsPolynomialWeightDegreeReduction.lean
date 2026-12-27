module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_08.StatedRules005To030AndVersion4_16Rule008
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-!
# Strip the leading term of a polynomial weight without splitting monomial powers

Differentiate the leading weighted term times `x` and add its binomial degree defect.
The remaining terms have a lower polynomial degree or a lower binomial exponent.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace PolynomialWeightDegreeReduction
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (x : Expr) := Expr.pow x (i (-1))
abbrev poly := Expr.fn "Pq" (.args [v "x"])
abbrev index := Expr.bind ⟨"rubi1", "Expon"⟩ "x" (.args [poly]) (.args [])
abbrev coefficient := Expr.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [poly]) (.args [index])
abbrev lead := mul coefficient (.pow (v "x") index)
abbrev weight := Expr.pow (mul (v "c") (v "x")) (v "m")
abbrev binomial := add (v "a") (mul (v "b") (.pow (v "x") (v "n")))
abbrev binomialPower := Expr.pow binomial (v "p")
abbrev degree := add (add (add (v "m") index) (mul (v "n") (v "p"))) (i 1)
abbrev mainTerm := mul (mul (mul (mul (v "x") weight) lead) binomialPower) (inv degree)
abbrev remaining := add (mul (mul weight binomialPower) (add poly (mul (i (-1)) lead)))
  (mul (mul (mul (mul (mul (v "n") (v "p")) (v "a")) (inv degree)) (mul weight lead))
    (.pow binomial (add (v "p") (i (-1)))))

end PolynomialWeightDegreeReduction
open PolynomialWeightDegreeReduction

/-- Strip the leading term of the polynomial without an integer test on the binomial index. -/
def rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex : CalculusRule where
  id := "integration.rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.8 P(x) (c x)^m (a+b x^n)^p:25"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction.body
  result := add mainTerm (v "I1")
  integrals := [("I1", remaining)]
  independent := rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction.independent
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.bind ⟨"rubi1", "Expon"⟩ "x"
      (.args [(.fn "Pq" (.args [(.var "x")]))]) (.args []))) (.app2 .mul (.var "n") (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction.priority
  description := "RUBI 1.1.3.8 #25: strip the polynomial leading term at arbitrary binomial index"
  provenance := rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction.provenance

/-- This rule uses polynomial recognition, coefficients, and degree. -/
noncomputable def rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads : List HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

private theorem rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    let r := rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex, rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction, mainTerm, remaining, degree, weight, lead, binomialPower, binomial, coefficient, index, poly] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false, Function.update_of_ne, Function.update_self,
    IsDifferentiableTerm, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, or_true, true_or, not_false_eq_true, true_and, and_true, zpow_neg_one,
    remaining, lead, binomial, degree, weight, binomialPower, coefficient, index, poly]
  read_rule
  obtain ⟨⟨hex, hp⟩, ⟨_, hd⟩, hD⟩ := hc
  obtain ⟨⟨hM, hQ⟩, hN, hB⟩ := hF
  have hf := (hP _ _).1 hp
  obtain ⟨k, K, hk, hK⟩ := degree_and_leading hC hX hf hd
  dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient] at hk hK
  simp only [hk.2, hK.2] at hD ⊢
  have hx := L.pow.ne_zero _ _ hN
  have hM0 := L.pow.ne_zero _ _ hM
  have hB0 := L.pow.ne_zero _ _ hB
  have hXk : P.powDefined x (k : 𝕜) := by
    simpa only [Int.cast_natCast] using L.pow.int_defined x (k : ℤ) hx
  have hB' := L.pow.defined_of_eq_add_int (-1) hB (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))
  have hLead := And.intro (And.intro (And.intro hex hk.1) (And.intro hex hK.1)) (And.intro (And.intro hex hk.1) hXk)
  refine ⟨⟨⟨⟨hM, hN, hB⟩, hQ, hLead⟩, ⟨⟨⟨hex, hk.1⟩, hD⟩, hM, hLead⟩, hN, hB'⟩,
    ⟨⟨⟨hM, hLead⟩, hN, hB⟩, ⟨hex, hk.1⟩, hD⟩, ?_⟩
  rw [L.pow_sub_one (p := env "m") hM0, L.pow_sub_one (p := (k : 𝕜)) hx,
    L.pow_sub_one (p := env "n") hx, L.pow_sub_one (p := env "p") hB0]
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  generalize P.pow x n = X, P.pow x (k : 𝕜) = Y, P.pow (c * x) m = F at *
  generalize P.pow (a + b * X) p = B, I.ext.fn "Pq" [x] = Q at *
  have hc0 := left_ne_zero_of_mul hM0
  field_simp [hD, hB0, hc0, hx]
  ring_nf at hD ⊢
  field_simp [hD]
  ring

theorem rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex_holds_of_laws (InterpretationLaws.realWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads]) _ rfl)⟩

theorem rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex_holds_of_laws (InterpretationLaws.complexWithHeads E)
      (hE Heads.isPolynomial (by simp [rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads]) _ rfl)⟩

/-- The weight `Pq = x³` at `x = 1` with binomial index `1/2` and `b = 0`. -/
theorem rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex_instance :
    let r := rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads ∧
      let env : String → ℝ := fun s => if s = "n" then 1/2 else if s = "x" ∨ s = "c" ∨ s = "a" then 1 else 0
      AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.conditions ∧
      TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  let r := rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex
  obtain ⟨E₀, h₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex_holds_real.1
  let E : HeadInterpretation ℝ := { E₀ with fn := fun _ xs => (xs.headD 0)^3, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads := by
    intro h hh m hm
    have h₀ := h₀ h hh m hm
    cases m <;> exact h₀
  have hP := hE Heads.isPolynomial (by simp [r, rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads]) _ rfl
  have hX := hE Heads.polynomialDegree (by simp [r, rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex.heads]) _ rfl
  let f : PartialFunction ℝ := ⟨fun v => v^3, fun _ => True⟩
  have hf : Heads.IsPolynomialFunction f := ⟨Polynomial.X ^ 3, fun _ => ⟨trivial, by simp [f]⟩⟩
  have hpoly : Heads.polynomialOfFunction f.val = (Polynomial.X : Polynomial ℝ) ^ 3 :=
    Heads.polynomialOfFunction_eq fun _ => by simp [f]
  have hD : E.bindDefined Heads.polynomialDegree.sym [f] [] :=
    (hX.2 _ _).2 ⟨hf, by rw [hpoly]; simp⟩
  have hdeg : E.bind Heads.polynomialDegree.sym [f.val] [] = 3 := by
    rw [OSR.Toolkit.exponent_head_eq_natDegree hX, hpoly]
    simp
  refine ⟨E, hE, ?_⟩
  simp only [r, rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReductionWithoutIntegerIndex, rubi01_01_03_08Rule020XPowerTimesPolynomialTimesBinomialPowerReduction]
  read_rule
  rw [show (FieldInterpretation.real.withHeadInterpretation E).ext = E from rfl]
  have hp : E.pred Heads.isPolynomial.sym [f] [] := (hP _ _).2 hf
  have hs : ∃ v, E.fnDefined "Pq" [v] := ⟨0, trivial⟩
  simp only [show (fun v => E.fn "Pq" [v]) = f.val from rfl,
    show (⟨f.val, fun v => E.fnDefined "Pq" [v]⟩ : PartialFunction ℝ) = f from rfl]
  dsimp only [Heads.isPolynomial] at hp
  dsimp only [Heads.polynomialDegree] at hD hdeg
  constructor
  · norm_num [hp, hD, hdeg, hs]
  · norm_num [E, PowerExtension.realWithHeads, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]


end OSR.Rubi
