module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BinomialPowerDegree
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Degree reduction for a binomial power times another power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace UnweightedPowerDegreeReduction

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (a : Expr) := Expr.pow a (i (-1))
abbrev x := v "x"
abbrev xToN := Expr.pow x (v "n")
abbrev xToN2 := Expr.pow x (v "n2")
abbrev binomial := add (v "d") (mul (v "e") xToN)
abbrev trinomial (noMiddle : Bool) :=
  add (if noMiddle then v "a" else add (v "a") (mul (v "b") xToN)) (mul (v "c") xToN2)
abbrev weighted (noMiddle : Bool) (q p : Expr) := mul (.pow binomial q) (.pow (trinomial noMiddle) p)
abbrev totalDegree := add (add (mul (v "n") (v "q")) (mul (v "n2") (v "p"))) (i 1)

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
  independent := ["d", "e", "n", "q", "a", "b", "c", "n2", "p"]
  conditions := [.ne totalDegree (i 0)]
  description := "Degree reduction template for binomial and trinomial powers"
  priority := 0
  provenance := {method := .derived, sources := []}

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
    obtain ⟨⟨hN, hB⟩, hN2, hC⟩ := hF
    have hB' := L.pow.defined_of_eq_add_int (-1) hB (by simp : env "q" + -1 = env "q" + ((-1 : ℤ) : 𝕜))
    have hC' := L.pow.defined_of_eq_add_int (-1) hC (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))
    refine ⟨⟨hc, ⟨⟨hN,hB'⟩,hN2,hC⟩, ⟨hN,hB⟩,hN2,hC'⟩,
      ⟨⟨⟨hN,hB⟩,hN2,hC⟩,hc⟩, ?_⟩
  case' false =>
    obtain ⟨⟨hN, hB⟩, ⟨_, hN2⟩, hC⟩ := hF
    have hB' := L.pow.defined_of_eq_add_int (-1) hB (by simp : env "q" + -1 = env "q" + ((-1 : ℤ) : 𝕜))
    have hC' := L.pow.defined_of_eq_add_int (-1) hC (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))
    refine ⟨⟨hc, ⟨⟨hN,hB'⟩,⟨hN,hN2⟩,hC⟩, hN, ⟨hN,hB⟩,⟨hN,hN2⟩,hC'⟩,
      ⟨⟨⟨hN,hB⟩,⟨hN,hN2⟩,hC⟩,hc⟩, ?_⟩
  all_goals
    have hx0 := L.pow.ne_zero _ _ hN
    have hB0 := L.pow.ne_zero _ _ hB
    have hC0 := L.pow.ne_zero _ _ hC
    rw [L.pow.pow_eq_pow_mul_zpow (-1) hx0 (by simp : env "n" + -1 = env "n" + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hx0 (by simp : env "n2" + -1 = env "n2" + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hB0 (by simp : env "q" + -1 = env "q" + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hC0 (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))]
    simp only [zpow_neg_one, mul_inv_rev]
    generalize env "d" = d, env "e" = e,
      env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at *
    generalize P.pow x n = X, P.pow x n2 = Y at *
    generalize P.pow (d+e*X) q = B at *
  swap
  · generalize P.pow (a+c*Y) p = C
    have h := BinomialPowerDegree.degree_balance (m := 0) (N := n) (N2 := n2) (p := p) (q := q) (bx := 0) hB0
      (by simpa using hC0 : a + 0 + c*Y ≠ 0)
    simp only [add_zero, mul_zero, zero_add] at h
    calc
      _ = (B*C) * (n*q+n2*p+1)⁻¹ *
        (1+(q*(e*(n*X))*(d+e*X)⁻¹+p*(n2*(c*Y))*(a+c*Y)⁻¹)+
          (n*q*d*(d+e*X)⁻¹+p*(n2*a)*(a+c*Y)⁻¹)) := by
        field_simp [hx0, hB0, hC0, hc]
      _ = _ := by rw [h, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  · generalize env "b" = b at *
    generalize P.pow (a+b*X+c*Y) p = C
    have h := BinomialPowerDegree.degree_balance (m := 0) (N := n) (N2 := n2) (p := p) (q := q) hB0 hC0
    simp only [add_zero, zero_add] at h
    calc
      _ = (B*C) * (n*q+n2*p+1)⁻¹ *
        (1+(q*(e*(n*X))*(d+e*X)⁻¹+p*(n*(b*X)+n2*(c*Y))*(a+b*X+c*Y)⁻¹)+
          (n*q*d*(d+e*X)⁻¹+p*(n2*a+(n2-n)*(b*X))*(a+b*X+c*Y)⁻¹)) := by
        field_simp [hx0, hB0, hC0, hc]; ring
      _ = _ := by rw [h, mul_assoc, inv_mul_cancel₀ hc, mul_one]

end UnweightedPowerDegreeReduction

open UnweightedPowerDegreeReduction

/-- Lower the nonmonomial powers without testing their exponents for integrality. -/
def rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction : CalculusRule where
  id := "integration.rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:30"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction.body
  result := result false
  integrals := [("I1", residual false)]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.var "q")) (.app2 .mul (.var "n2") (.var "p"))) (.int 1)) (.int 0)]
  independent := rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction.independent
  priority := rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction.priority
  description := "RUBI 1.2.3.3 #30: degree reduction with independent monomial exponents"
  provenance := rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction.provenance

theorem rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction_holds_real :
    rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction.HoldsForAllExponents .real :=
  UnweightedPowerDegreeReduction.holds InterpretationLaws.real false

example :
    let env : String → ℝ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "n2" then 3
      else if k = "a" ∨ k = "d" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction.body := by
  norm_num [rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction, rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

theorem rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction_holds_complex :
    rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  UnweightedPowerDegreeReduction.holds InterpretationLaws.complex false

example :
    let env : String → ℂ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "n2" then 3
      else if k = "a" ∨ k = "d" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction.body := by
  norm_num [rubi01_02_03_03Rule038GeneralTrinomialPowerDegreeReduction, rubi01_02_03_03Rule038BinomialPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

/-- Lower the nonmonomial powers without testing their exponents for integrality. -/
def rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction : CalculusRule where
  id := "integration.rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:31"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_03_03Rule039TwoBinomialPowersReduction.body
  result := result true
  integrals := [("I1", residual true)]
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "n") (.var "q")) (.app2 .mul (.var "n2") (.var "p"))) (.int 1)) (.int 0)]
  independent := rubi01_02_03_03Rule039TwoBinomialPowersReduction.independent
  priority := rubi01_02_03_03Rule039TwoBinomialPowersReduction.priority
  description := "RUBI 1.2.3.3 #31: degree reduction with independent monomial exponents"
  provenance := rubi01_02_03_03Rule039TwoBinomialPowersReduction.provenance

theorem rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction_holds_real :
    rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction.HoldsForAllExponents .real :=
  UnweightedPowerDegreeReduction.holds InterpretationLaws.real true

example :
    let env : String → ℝ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "n2" then 3
      else if k = "a" ∨ k = "d" ∨ k = "x" then 1 else 0
    AllConditionsHold .real .real env rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction.body := by
  norm_num [rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction, rubi01_02_03_03Rule039TwoBinomialPowersReduction, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

theorem rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction_holds_complex :
    rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  UnweightedPowerDegreeReduction.holds InterpretationLaws.complex true

example :
    let env : String → ℂ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "n2" then 3
      else if k = "a" ∨ k = "d" ∨ k = "x" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction.body := by
  norm_num [rubi01_02_03_03Rule039GeneralBinomialPowerDegreeReduction, rubi01_02_03_03Rule039TwoBinomialPowersReduction, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]

end OSR.Rubi
