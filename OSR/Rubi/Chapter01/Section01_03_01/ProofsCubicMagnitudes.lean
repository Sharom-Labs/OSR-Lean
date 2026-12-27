module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules001To020
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.PolynomialCoefficients
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Factor the magnitude of a cubic without splitting its phase -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer

private theorem real_laws (E : HeadInterpretation ℝ) :
    Laws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) where
  absDefined := MagnitudePowerTransfer.real.absDefined
  absMul := MagnitudePowerTransfer.real.absMul
  pos := MagnitudePowerTransfer.real.pos
  powPos := MagnitudePowerTransfer.real.powPos
  split := MagnitudePowerTransfer.real.split
  mulPow := MagnitudePowerTransfer.real.mulPow
  addPow := MagnitudePowerTransfer.real.addPow

private theorem complex_laws (E : HeadInterpretation ℂ) :
    Laws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) where
  absDefined := MagnitudePowerTransfer.complex.absDefined
  absMul := MagnitudePowerTransfer.complex.absMul
  pos := MagnitudePowerTransfer.complex.pos
  powPos := MagnitudePowerTransfer.complex.powPos
  split := MagnitudePowerTransfer.complex.split
  mulPow := MagnitudePowerTransfer.complex.mulPow
  addPow := MagnitudePowerTransfer.complex.addPow

namespace CubicMagnitudes

abbrev poly := Expr.fn "Px" (.args [v "x"])
abbrev coefficient (j : ℤ) := Expr.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [poly]) (.args [.int j])
abbrev first := add (coefficient 2) (mul (coefficient 3) (v "x"))
abbrev second := add (coefficient 1) (mul (coefficient 3) (sqExpr (v "x")))
abbrev power (u : Expr) := Expr.pow u (v "p")
abbrev rewrite := mul (mul (power (phase poly)) (.pow (power (magnitude (coefficient 3))) (.int (-1))))
  (mul (power (magnitude first)) (power (magnitude second)))

end CubicMagnitudes
open CubicMagnitudes

/-- Use the original phase while factoring the magnitude into linear and quadratic parts. -/
def rubi01_03_01Rule006FactorPolynomialMagnitudes : CalculusRule where
  id := "integration.rubi01_03_01Rule006FactorPolynomialMagnitudes"; legacyId := some "rubi:1 Algebraic functions/1.3 Polynomial products/1.3.1 u (a+b x+c x^2+d x^3)^p:6"
  shape := .antiderivRec; x := "x"
  body := rubi01_03_01Rule006PolynomialPowerRewriting.body
  result := .var "I1"
  integrals := [("I1", rewrite)]
  independent := rubi01_03_01Rule006PolynomialPowerRewriting.independent
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args []),
    .ge (.int 3) (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [])),
    .ne (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])) (.int 0),
    .eq (.app2 .add (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 1)])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 2)]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 0)]))) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Px" (.args [(.var "x")]))]) (.args [(.int 3)])))) (.int 0)]
  priority := rubi01_03_01Rule006PolynomialPowerRewriting.priority
  description := "RUBI 1.3.1 #6: factor the magnitude of the cubic"
  provenance := rubi01_03_01Rule006PolynomialPowerRewriting.provenance

/-- This rule uses polynomial recognition, coefficients, and degree. -/
noncomputable def rubi01_03_01Rule006FactorPolynomialMagnitudes.heads : List HeadSemantics :=
  [Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree]

private theorem rubi01_03_01Rule006FactorPolynomialMagnitudes_holds_of_laws {𝕜 : Type} [RCLike 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (LP : PolynomialLawsNearPoint I P) (S : Laws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    let r := rubi01_03_01Rule006FactorPolynomialMagnitudes
    ReductionHoldsForAllExponents I P "x" r.conditions r.body r.result r.integrals := by
  let L := LP.toInterpretationLawsNearPoint.toInterpretationLaws
  refine L.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_01Rule006FactorPolynomialMagnitudes, rubi01_03_01Rule006PolynomialPowerRewriting, CubicMagnitudes.rewrite, first, second, power,
    poly, coefficient, phase, magnitude, sqExpr] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨hex, hp⟩, ⟨_, hdeg⟩, ⟨_, hLead⟩, _, hEq⟩ := hc
  have hf := (hP _ _).1 hp
  obtain ⟨k0, k1, k2, k3, hk0, hk1, hk2, hk3, hv⟩ :=
    polynomial_coefficients_of_degree_le_three LP hC hX hf hdeg
  dsimp only [Heads.polynomialCoefficient] at hk0 hk1 hk2 hk3 hv
  simp only [hk0.2, hk1.2, hk2.2, hk3.2] at hLead hEq ⊢
  have hT : (k2 + k3*x) * (k1 + k3*x^2) = k3 * I.ext.fn "Px" [x] := by
    rw [hv x]
    linear_combination hEq
  have hp0 := L.pow.ne_zero _ _ hF.2
  have huv : (k2 + k3*x) * (k1 + k3*x^2) ≠ 0 := by
    rw [hT]
    exact mul_ne_zero hLead hp0
  obtain ⟨hPhase, ePhase⟩ := S.split hF.2
  have hPpos := S.pos hp0
  have hd := S.pos hLead
  have hu := S.pos (left_ne_zero_of_mul huv)
  have hv := S.pos (right_ne_zero_of_mul huv)
  have pd := S.powPos (p := env "p") hd
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
  · exact ⟨⟨hF.1, ⟨hF.1, S.absDefined _⟩, L.pow.ne_zero _ _ (S.powPos (p := env "p") hPpos)⟩, hPhase⟩
  · exact ⟨⟨⟨⟨hex, hk3.1⟩, S.absDefined _⟩, pd⟩, L.pow_ne pd⟩
  · exact ⟨⟨⟨⟨hex, hk2.1⟩, hex, hk3.1⟩, S.absDefined _⟩, S.powPos hu⟩
  · exact ⟨⟨⟨⟨hex, hk1.1⟩, hex, hk3.1⟩, S.absDefined _⟩, S.powPos hv⟩
  · rw [← S.mulPow hu hv, ← S.absMul, hT, S.absMul, S.mulPow hd hPpos,
      mul_assoc, inv_mul_cancel_left₀ (L.pow_ne pd), ePhase]

theorem rubi01_03_01Rule006FactorPolynomialMagnitudes_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule006FactorPolynomialMagnitudes.heads rubi01_03_01Rule006FactorPolynomialMagnitudes .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule006FactorPolynomialMagnitudes.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_01Rule006FactorPolynomialMagnitudes_holds_of_laws (PolynomialLawsNearPoint.realWithHeads E) (real_laws E)
      (hE Heads.isPolynomial (by simp [rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl)⟩

theorem rubi01_03_01Rule006FactorPolynomialMagnitudes_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule006FactorPolynomialMagnitudes.heads rubi01_03_01Rule006FactorPolynomialMagnitudes .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule006FactorPolynomialMagnitudes.heads, Heads.isPolynomial, Heads.polynomialQuotient, Heads.polynomialRemainder,
      Heads.polynomialCoefficient, Heads.polynomialDegree],
    fun E hE => rubi01_03_01Rule006FactorPolynomialMagnitudes_holds_of_laws (PolynomialLawsNearPoint.complexWithHeads E) (complex_laws E)
      (hE Heads.isPolynomial (by simp [rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl)
      (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl)⟩

/-- The cubic `x³` at `x = 1` and exponent `1/2`, outside the original integer test. -/
theorem rubi01_03_01Rule006FactorPolynomialMagnitudes_instance :
    let r := rubi01_03_01Rule006FactorPolynomialMagnitudes
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi01_03_01Rule006FactorPolynomialMagnitudes.heads ∧
      let env : String → ℝ := fun s => if s = "p" then 1/2 else if s = "x" then 1 else 0
      AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.conditions ∧
      TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env r.body := by
  let r := rubi01_03_01Rule006FactorPolynomialMagnitudes
  obtain ⟨E₀, h₀⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi01_03_01Rule006FactorPolynomialMagnitudes_holds_real.1
  let E : HeadInterpretation ℝ := { E₀ with fn := fun _ xs => (xs.headD 0)^3, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi01_03_01Rule006FactorPolynomialMagnitudes.heads := by
    intro h hh m hm
    have h₀ := h₀ h hh m hm
    cases m <;> exact h₀
  have hP := hE Heads.isPolynomial (by simp [r, rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl
  have hC := hE Heads.polynomialCoefficient (by simp [r, rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl
  have hX := hE Heads.polynomialDegree (by simp [r, rubi01_03_01Rule006FactorPolynomialMagnitudes.heads]) _ rfl
  let f : PartialFunction ℝ := ⟨fun v => v^3, fun _ => True⟩
  have hf : Heads.IsPolynomialFunction f := ⟨Polynomial.X ^ 3, fun _ => ⟨trivial, by simp [f]⟩⟩
  have hpoly : Heads.polynomialOfFunction f.val = (Polynomial.X : Polynomial ℝ) ^ 3 :=
    Heads.polynomialOfFunction_eq fun _ => by simp [f]
  have hD : E.bindDefined Heads.polynomialDegree.sym [f] [] :=
    (hX.2 _ _).2 ⟨hf, by rw [hpoly]; simp⟩
  have hdeg : E.bind Heads.polynomialDegree.sym [f.val] [] = 3 := by
    rw [OSR.Toolkit.exponent_head_eq_natDegree hX, hpoly]
    simp
  have hcoef (n : ℕ) : E.bindDefined Heads.polynomialCoefficient.sym [f] [(n : ℝ)] ∧
      E.bind Heads.polynomialCoefficient.sym [f.val] [(n : ℝ)] = if n = 3 then 1 else 0 := by
    obtain ⟨hd, he⟩ := coefficient_head_eq_polynomial_coeff hC hf n (rfl : (n : ℝ) = n)
    exact ⟨hd, by rw [he, hpoly, Polynomial.coeff_X_pow]⟩
  refine ⟨E, hE, ?_⟩
  simp only [r, rubi01_03_01Rule006FactorPolynomialMagnitudes, rubi01_03_01Rule006PolynomialPowerRewriting]
  read_rule
  rw [show (FieldInterpretation.real.withHeadInterpretation E).ext = E from rfl]
  have hp : E.pred Heads.isPolynomial.sym [f] [] := (hP _ _).2 hf
  have hs : ∃ v, E.fnDefined "Px" [v] := ⟨0, trivial⟩
  have h0 := hcoef 0
  have h1 := hcoef 1
  have h2 := hcoef 2
  have h3 := hcoef 3
  norm_num [Heads.polynomialCoefficient] at h0 h1 h2 h3
  simp only [show (fun v => E.fn "Px" [v]) = f.val from rfl,
    show (⟨f.val, fun v => E.fnDefined "Px" [v]⟩ : PartialFunction ℝ) = f from rfl]
  dsimp only [Heads.isPolynomial] at hp
  dsimp only [Heads.polynomialDegree] at hD hdeg
  constructor
  · simp [hp, hD, hdeg, h0, h1, h2, h3, hs]
  · norm_num [E, PowerExtension.realWithHeads, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

end OSR.Rubi
