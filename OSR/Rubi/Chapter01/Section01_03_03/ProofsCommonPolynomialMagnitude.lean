module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedRules006To020
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Extract the common polynomial magnitude without redistributing phases -/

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

namespace CommonPolynomialMagnitude
abbrev u := Expr.fn "u" (.args [v "x"])
abbrev f (k : String) := Expr.fn k (.args [v "x"])
abbrev ra := mul (f "R") (f "A")
abbrev rb := mul (f "R") (f "B")
abbrev quotient (z : Expr) := Expr.bind ⟨"rubi1", "PolynomialQuotient"⟩ "x" (.args [z, f "R"]) (.args [v "x"])
end CommonPolynomialMagnitude
open CommonPolynomialMagnitude

private theorem split_common {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P) {r a b p q : 𝕜}
    (ha : P.powDefined (r*a) p) (hb : P.powDefined (r*b) q) :
    let ar := I.fn .abs (r*a); let br := I.fn .abs (r*b)
    ar ≠ 0 ∧ br ≠ 0 ∧ P.powDefined (r*a*ar⁻¹) p ∧ P.powDefined (r*b*br⁻¹) q ∧
      P.powDefined (I.fn .abs r) (p+q) ∧ P.powDefined (I.fn .abs a) p ∧ P.powDefined (I.fn .abs b) q ∧
      (P.pow (r*a*ar⁻¹) p * P.pow (r*b*br⁻¹) q) *
        ((P.pow (I.fn .abs r) (p+q) * P.pow (I.fn .abs a) p) * P.pow (I.fn .abs b) q) =
        P.pow (r*a) p * P.pow (r*b) q := by
  dsimp only
  have an := L.pow.ne_zero _ _ ha
  have bn := L.pow.ne_zero _ _ hb
  have rp := S.pos (left_ne_zero_of_mul an)
  have ap := S.pos (right_ne_zero_of_mul an)
  have bp := S.pos (right_ne_zero_of_mul bn)
  obtain ⟨da, ea⟩ := S.split ha
  obtain ⟨db, eb⟩ := S.split hb
  refine ⟨L.pow.ne_zero _ _ (S.powPos (p := p) (S.pos an)),
    L.pow.ne_zero _ _ (S.powPos (p := q) (S.pos bn)), da, db, S.powPos rp, S.powPos ap, S.powPos bp, ?_⟩
  rw [← ea, ← eb, S.addPow rp, S.absMul r a, S.absMul r b, S.mulPow rp ap, S.mulPow rp bp]
  ring

/-- Extract the common magnitude for all exponents defined on the original products. -/
def rubi01_03_03Rule006CommonPolynomialMagnitude : CalculusRule :=
  { rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting with
    id := "integration.rubi01_03_03Rule006CommonPolynomialMagnitude"
    conditions := rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.conditions.drop 4
    integrals := [("I1", mul u (mul (mul (.pow (phase ra) (v "p")) (.pow (phase rb) (v "q")))
      (mul (mul (.pow (magnitude (f "R")) (add (v "p") (v "q")))
        (.pow (magnitude (quotient ra)) (v "p"))) (.pow (magnitude (quotient rb)) (v "q")))))] }

noncomputable def rubi01_03_03Rule006CommonPolynomialMagnitude.heads : List HeadSemantics := rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads

private theorem rubi01_03_03Rule006CommonPolynomialMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Rule006CommonPolynomialMagnitude.conditions rubi01_03_03Rule006CommonPolynomialMagnitude.body rubi01_03_03Rule006CommonPolynomialMagnitude.result rubi01_03_03Rule006CommonPolynomialMagnitude.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_03Rule006CommonPolynomialMagnitude, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting, List.drop_succ_cons, List.drop_zero,
    u, f, ra, rb, quotient, merged, mul, phase, inv, magnitude, add, v] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩⟩ := hc
  obtain ⟨⟨hu, ⟨hR, hA⟩, hp⟩, ⟨-, hB⟩, hq⟩ := hF
  have hr := (hP _ _).1 h1
  have ha := (hP _ _).1 h2
  have hb := (hP _ _).1 h3
  have q1 := polynomialQuotient_of_product hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "A" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "A" [v]⟩)
    hr ha (fun v => ⟨⟨(hr.choose_spec v).1, (ha.choose_spec v).1⟩, rfl⟩) ⟨x, left_ne_zero_of_mul (L.pow.ne_zero _ _ hq)⟩ x
  have q2 := polynomialQuotient_of_product hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "B" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "B" [v]⟩)
    hr hb (fun v => ⟨⟨(hr.choose_spec v).1, (hb.choose_spec v).1⟩, rfl⟩) ⟨x, left_ne_zero_of_mul (L.pow.ne_zero _ _ hq)⟩ x
  dsimp only [Heads.polynomialQuotient] at q1 q2
  rw [q1.2, q2.2]
  obtain ⟨a0, b0, da, db, dr, qa, qb, val⟩ := split_common L S hp hq
  refine ⟨?_, ?_⟩
  · exact ⟨hu, ⟨⟨⟨⟨⟨hR, hA⟩, ⟨⟨hR, hA⟩, S.absDefined _⟩, a0⟩, da⟩,
        ⟨⟨⟨hR, hB⟩, ⟨⟨hR, hB⟩, S.absDefined _⟩, b0⟩, db⟩⟩,
      ⟨⟨⟨hR, S.absDefined _⟩, Or.inr dr⟩, ⟨⟨⟨⟨⟨x, hR, hA⟩, s1⟩, q1.1⟩, S.absDefined _⟩, qa⟩⟩,
      ⟨⟨⟨⟨⟨x, hR, hB⟩, s1⟩, q2.1⟩, S.absDefined _⟩, qb⟩⟩⟩
  · rw [val]; ring

theorem rubi01_03_03Rule006CommonPolynomialMagnitude_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule006CommonPolynomialMagnitude.heads rubi01_03_03Rule006CommonPolynomialMagnitude .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule006CommonPolynomialMagnitude.heads, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient],
      fun E hE => rubi01_03_03Rule006CommonPolynomialMagnitude_holds_of_laws (InterpretationLaws.realWithHeads E) (real_laws E) (hE Heads.isPolynomial (by simp [rubi01_03_03Rule006CommonPolynomialMagnitude.heads, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_03_03Rule006CommonPolynomialMagnitude.heads, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads]) _ rfl)⟩

theorem rubi01_03_03Rule006CommonPolynomialMagnitude_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule006CommonPolynomialMagnitude.heads rubi01_03_03Rule006CommonPolynomialMagnitude .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule006CommonPolynomialMagnitude.heads, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient],
      fun E hE => rubi01_03_03Rule006CommonPolynomialMagnitude_holds_of_laws (InterpretationLaws.complexWithHeads E) (complex_laws E) (hE Heads.isPolynomial (by simp [rubi01_03_03Rule006CommonPolynomialMagnitude.heads, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_03_03Rule006CommonPolynomialMagnitude.heads, rubi01_03_03Rule006FunctionTimesTwoPowersOfTwoPolynomialsRewriting.heads]) _ rfl)⟩
/-- Extract the common magnitude for all exponents defined on the original products. -/
def rubi01_03_03Rule007CommonPolynomialMagnitude : CalculusRule :=
  { rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting with
    id := "integration.rubi01_03_03Rule007CommonPolynomialMagnitude"
    conditions := rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.conditions.drop 2
    integrals := [("I1", mul (mul u (quotient ra)) (merged (f "R") rb (quotient rb) (.int 1) (v "q")))] }

noncomputable def rubi01_03_03Rule007CommonPolynomialMagnitude.heads : List HeadSemantics := rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads

private theorem rubi01_03_03Rule007CommonPolynomialMagnitude_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (S : Laws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_03_03Rule007CommonPolynomialMagnitude.conditions rubi01_03_03Rule007CommonPolynomialMagnitude.body rubi01_03_03Rule007CommonPolynomialMagnitude.result rubi01_03_03Rule007CommonPolynomialMagnitude.integrals := by
  refine InterpretationLaws.same_integral L (by decide) fun env hc x hF => ?_
  simp only [rubi01_03_03Rule007CommonPolynomialMagnitude, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting, List.drop_succ_cons, List.drop_zero,
    u, f, ra, rb, quotient, merged, mul, phase, inv, magnitude, add, v] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨⟨s1, h1⟩, ⟨s2, h2⟩, ⟨s3, h3⟩⟩ := hc
  obtain ⟨⟨hu, hR, hA⟩, ⟨-, hB⟩, hq⟩ := hF
  have rb0 := L.pow.ne_zero _ _ hq
  have hr := (hP _ _).1 h1
  have ha := (hP _ _).1 h2
  have hb := (hP _ _).1 h3
  have q1 := polynomialQuotient_of_product hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "A" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "A" [v]⟩)
    hr ha (fun v => ⟨⟨(hr.choose_spec v).1, (ha.choose_spec v).1⟩, rfl⟩) ⟨x, left_ne_zero_of_mul (L.pow.ne_zero _ _ hq)⟩ x
  have q2 := polynomialQuotient_of_product hQ
    (f := ⟨fun v => I.ext.fn "R" [v] * I.ext.fn "B" [v],
        fun v => I.ext.fnDefined "R" [v] ∧ I.ext.fnDefined "B" [v]⟩)
    hr hb (fun v => ⟨⟨(hr.choose_spec v).1, (hb.choose_spec v).1⟩, rfl⟩) ⟨x, left_ne_zero_of_mul (L.pow.ne_zero _ _ hq)⟩ x
  dsimp only [Heads.polynomialQuotient] at q1 q2
  rw [q1.2, q2.2]
  let r := I.ext.fn "R" [x]
  let b := I.ext.fn "B" [x]
  have r0 : r ≠ 0 := left_ne_zero_of_mul rb0
  have h1 := L.pow.int_defined r 1 r0
  obtain ⟨a0, b0, da, db, dr, qb, val⟩ := values L S (show r*b = r*b from rfl) h1 hq
  have e1 : P.pow r 1 = r := by simpa using L.pow.pow_int r 1
  have e2 : P.pow (r * (I.fn .abs r)⁻¹) 1 = r * (I.fn .abs r)⁻¹ := by
    simpa using L.pow.pow_int (r * (I.fn .abs r)⁻¹) 1
  rw [Int.cast_one, e1, e2] at val
  rw [Int.cast_one] at dr
  refine ⟨?_, ?_⟩
  · exact ⟨⟨hu, ⟨⟨⟨x, hR, hA⟩, s1⟩, q1.1⟩⟩,
      ⟨⟨hR, ⟨hR, S.absDefined _⟩, a0⟩,
       ⟨⟨⟨hR, hB⟩, ⟨⟨hR, hB⟩, S.absDefined _⟩, b0⟩, db⟩⟩,
      ⟨⟨hR, S.absDefined _⟩, Or.inr dr⟩, ⟨⟨⟨⟨⟨x, hR, hB⟩, s1⟩, q2.1⟩, S.absDefined _⟩, qb⟩⟩
  · dsimp [r, b] at val
    rw [val]; ring

theorem rubi01_03_03Rule007CommonPolynomialMagnitude_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule007CommonPolynomialMagnitude.heads rubi01_03_03Rule007CommonPolynomialMagnitude .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule007CommonPolynomialMagnitude.heads, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient],
      fun E hE => rubi01_03_03Rule007CommonPolynomialMagnitude_holds_of_laws (InterpretationLaws.realWithHeads E) (real_laws E) (hE Heads.isPolynomial (by simp [rubi01_03_03Rule007CommonPolynomialMagnitude.heads, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_03_03Rule007CommonPolynomialMagnitude.heads, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads]) _ rfl)⟩

theorem rubi01_03_03Rule007CommonPolynomialMagnitude_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule007CommonPolynomialMagnitude.heads rubi01_03_03Rule007CommonPolynomialMagnitude .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule007CommonPolynomialMagnitude.heads, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient],
      fun E hE => rubi01_03_03Rule007CommonPolynomialMagnitude_holds_of_laws (InterpretationLaws.complexWithHeads E) (complex_laws E) (hE Heads.isPolynomial (by simp [rubi01_03_03Rule007CommonPolynomialMagnitude.heads, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_03_03Rule007CommonPolynomialMagnitude.heads, rubi01_03_03Rule007FunctionTimesTwoPolynomialsTimesPowerOfTwoPolynomialsRewriting.heads]) _ rfl)⟩

end OSR.Rubi
