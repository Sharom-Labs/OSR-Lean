module

public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules001To022OfXPowerTimesPowersOfBinomialAndTrinomial
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Degree reduction for powers with independent monomial exponents

Differentiate `x` times the original product. Subtract its designated leading-degree term,
leaving a residual for each of the two nonmonomial factors. There is no need to factor a
power of a coefficient, or to identify the two monomial exponents.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace GeneralPowerDegreeReduction

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (a : Expr) := Expr.pow a (i (-1))
abbrev x := v "x"
abbrev xToN := Expr.pow x (v "n")
abbrev xToN2 := Expr.pow x (v "n2")
abbrev monomialPower := Expr.pow (mul (v "f") x) (v "m")
abbrev binomial := add (v "d") (mul (v "e") xToN)
abbrev trinomial (noMiddle : Bool) :=
  add (if noMiddle then v "a" else add (v "a") (mul (v "b") xToN)) (mul (v "c") xToN2)
abbrev weighted (noMiddle : Bool) (q p : Expr) := mul (mul monomialPower (.pow binomial q)) (.pow (trinomial noMiddle) p)
abbrev totalDegree := add (add (add (v "m") (mul (v "n") (v "q"))) (mul (v "n2") (v "p"))) (i 1)

def residual (noMiddle : Bool) :=
  let binomialDefect := mul (mul (v "n") (v "q")) (v "d")
  let trinomialDefect := if noMiddle then mul (v "n2") (v "a") else
    add (mul (v "n2") (v "a")) (mul (add (v "n2") (mul (i (-1)) (v "n"))) (mul (v "b") xToN))
  mul (inv totalDegree) (add
    (mul binomialDefect (weighted noMiddle (add (v "q") (i (-1))) (v "p")))
    (mul (mul (v "p") trinomialDefect) (weighted noMiddle (v "q") (add (v "p") (i (-1))))))

def result (noMiddle : Bool) := add (mul (mul x (weighted noMiddle (v "q") (v "p"))) (inv totalDegree)) (v "I1")

private def template (noMiddle : Bool) : CalculusRule where
  id := ""; shape := .antiderivRec; x := "x"
  body := weighted noMiddle (v "q") (v "p")
  result := result noMiddle; integrals := [("I1", residual noMiddle)]
  independent := ["f", "m", "d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.ne totalDegree (i 0)]
  description := "Degree reduction template for binomial and trinomial powers"
  priority := 0
  provenance := {method := .derived, sources := []}

private theorem degree_balance {𝕜 : Type} [Field 𝕜] {a d e bx cx N N2 xN m q p : 𝕜}
    (B0 : d+e*xN ≠ 0) (C0 : a+bx+cx ≠ 0) :
    1 + m + (q*(e*(N*xN))*(d+e*xN)⁻¹ + p*(N*bx+N2*cx)*(a+bx+cx)⁻¹) +
      (N*q*d*(d+e*xN)⁻¹ + p*(N2*a+(N2-N)*bx)*(a+bx+cx)⁻¹) = m+N*q+N2*p+1 := by
  calc
    _ = 1+m + N*q*((d+e*xN)*(d+e*xN)⁻¹) + N2*p*((a+bx+cx)*(a+bx+cx)⁻¹) := by ring
    _ = _ := by simp [B0, C0]; ring

private theorem holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (noMiddle : Bool) :
    ReductionHoldsForAllExponents I P "x" [.ne totalDegree (i 0)] (weighted noMiddle (v "q") (v "p"))
      (result noMiddle) [("I1", residual noMiddle)] := by
  cases noMiddle
  case' false =>
    refine InterpretationLaws.reduction_holds L (derivative% (template false)) rfl (by decide) fun env hc x hF => ?_
  case' true =>
    refine InterpretationLaws.reduction_holds L (derivative% (template true)) rfl (by decide) fun env hc x hF => ?_
  all_goals
    simp only [template, ite_true, ite_false, Bool.false_eq_true, result, residual, weighted, trinomial] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false, Function.update_of_ne, Function.update_self,
      IsDifferentiableTerm, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, or_true, true_or, not_false_eq_true, true_and, and_true, zpow_neg_one,
      residual, weighted, trinomial, ite_true, ite_false, Bool.false_eq_true]
    read_rule
  case' true =>
    obtain ⟨⟨hM, hN, hB⟩, hN2, hC⟩ := hF
    have hB' := L.pow.defined_of_eq_add_int (-1) hB (by simp : env "q" + -1 = env "q" + ((-1 : ℤ) : 𝕜))
    have hC' := L.pow.defined_of_eq_add_int (-1) hC (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))
    refine ⟨⟨hc, ⟨⟨hM,hN,hB'⟩,hN2,hC⟩, ⟨hM,hN,hB⟩,hN2,hC'⟩,
      ⟨⟨⟨hM,hN,hB⟩,hN2,hC⟩,hc⟩, ?_⟩
  case' false =>
    obtain ⟨⟨hM, hN, hB⟩, ⟨_, hN2⟩, hC⟩ := hF
    have hB' := L.pow.defined_of_eq_add_int (-1) hB (by simp : env "q" + -1 = env "q" + ((-1 : ℤ) : 𝕜))
    have hC' := L.pow.defined_of_eq_add_int (-1) hC (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))
    refine ⟨⟨hc, ⟨⟨hM,hN,hB'⟩,⟨hN,hN2⟩,hC⟩, hN, ⟨hM,hN,hB⟩,⟨hN,hN2⟩,hC'⟩,
      ⟨⟨⟨hM,hN,hB⟩,⟨hN,hN2⟩,hC⟩,hc⟩, ?_⟩
  all_goals
    have hM0 := L.pow.ne_zero _ _ hM
    have hx0 := L.pow.ne_zero _ _ hN
    have hB0 := L.pow.ne_zero _ _ hB
    have hC0 := L.pow.ne_zero _ _ hC
    rw [L.pow.pow_eq_pow_mul_zpow (-1) hM0 (by simp : env "m" + -1 = env "m" + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hx0 (by simp : env "n" + -1 = env "n" + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hx0 (by simp : env "n2" + -1 = env "n2" + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hB0 (by simp : env "q" + -1 = env "q" + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hC0 (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))]
    simp only [zpow_neg_one, mul_inv_rev]
    generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e,
      env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
    generalize P.pow x n = X, P.pow x n2 = Y, P.pow (f*x) m = A at *
    generalize P.pow (d+e*X) q = B at *
    have hf0 := left_ne_zero_of_mul hM0
  swap
  · generalize P.pow (a+c*Y) p = C
    have h := degree_balance (m := m) (N := n) (N2 := n2) (p := p) (q := q) (bx := 0) hB0
      (by simpa using hC0 : a + 0 + c*Y ≠ 0)
    simp only [add_zero, mul_zero, zero_add] at h
    calc
      _ = (A*B*C) * (m+n*q+n2*p+1)⁻¹ *
        (1+m+(q*(e*(n*X))*(d+e*X)⁻¹+p*(n2*(c*Y))*(a+c*Y)⁻¹)+
          (n*q*d*(d+e*X)⁻¹+p*(n2*a)*(a+c*Y)⁻¹)) := by
        field_simp [hx0, hf0, hB0, hC0, hc]; ring
      _ = _ := by rw [h, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  · generalize env "b" = b at *
    generalize P.pow (a+b*X+c*Y) p = C
    have h := degree_balance (m := m) (N := n) (N2 := n2) (p := p) (q := q) hB0 hC0
    calc
      _ = (A*B*C) * (m+n*q+n2*p+1)⁻¹ *
        (1+m+(q*(e*(n*X))*(d+e*X)⁻¹+p*(n*(b*X)+n2*(c*Y))*(a+b*X+c*Y)⁻¹)+
          (n*q*d*(d+e*X)⁻¹+p*(n2*a+(n2-n)*(b*X))*(a+b*X+c*Y)⁻¹)) := by
        field_simp [hx0, hf0, hB0, hC0, hc]; ring
      _ = _ := by rw [h, mul_assoc, inv_mul_cancel₀ hc, mul_one]

end GeneralPowerDegreeReduction

open GeneralPowerDegreeReduction

/-- Lower the nonmonomial powers without testing their exponents for integrality. -/
def rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction : CalculusRule where
  id := "integration.rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:25"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction.body
  result := result false
  integrals := [("I1", residual false)]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
    (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "n2") (.var "p"))) (.int 1)) (.int 0)]
  independent := rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction.independent
  priority := rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction.priority
  description := "RUBI 1.2.3.4 #25: degree reduction with independent monomial exponents"
  provenance := rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction.provenance

theorem rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction_holds_real :
    rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction.HoldsForAllExponents .real :=
  GeneralPowerDegreeReduction.holds InterpretationLaws.real false

example :
    let env : String → ℝ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "n2" then 3
      else if k = "a" ∨ k = "d" ∨ k = "f" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction.body := by
  norm_num [rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction, rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

theorem rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction_holds_complex :
    rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction.HoldsForAllExponents .complex :=
  GeneralPowerDegreeReduction.holds InterpretationLaws.complex false

example :
    let env : String → ℂ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "n2" then 3
      else if k = "a" ∨ k = "d" ∨ k = "f" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction.body := by
  norm_num [rubi01_02_03_04Rule019GeneralTrinomialPowerDegreeReduction, rubi01_02_03_04Rule019XPowerTimesBinomialPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

/-- Lower the nonmonomial powers without testing their exponents for integrality. -/
def rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction : CalculusRule where
  id := "integration.rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:26"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction.body
  result := result true
  integrals := [("I1", residual true)]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m")
    (.app2 .mul (.var "n") (.var "q"))) (.app2 .mul (.var "n2") (.var "p"))) (.int 1)) (.int 0)]
  independent := rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction.independent
  priority := rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction.priority
  description := "RUBI 1.2.3.4 #26: degree reduction with independent monomial exponents"
  provenance := rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction.provenance

theorem rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction_holds_real :
    rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction.HoldsForAllExponents .real :=
  GeneralPowerDegreeReduction.holds InterpretationLaws.real true

example :
    let env : String → ℝ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "n2" then 3
      else if k = "a" ∨ k = "d" ∨ k = "f" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction.body := by
  norm_num [rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction, rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

theorem rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction_holds_complex :
    rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction.HoldsForAllExponents .complex :=
  GeneralPowerDegreeReduction.holds InterpretationLaws.complex true

example :
    let env : String → ℂ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "n2" then 3
      else if k = "a" ∨ k = "d" ∨ k = "f" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction.body := by
  norm_num [rubi01_02_03_04Rule020GeneralBinomialPowerDegreeReduction, rubi01_02_03_04Rule020XPowerTimesTwoBinomialPowersReduction, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

end OSR.Rubi
