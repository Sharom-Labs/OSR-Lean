module

public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Degree reduction for two affine powers times a quadratic power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

namespace AffineQuadraticDegree

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (a : Expr) := Expr.pow a (.int (-1))
def firstAffine := add (v "d") (mul (v "e") (v "x"))
def secondAffine := add (v "f") (mul (v "g") (v "x"))
def quadratic := add (add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (i 2)))
def ν := add (add (add (v "m") (v "n")) (mul (i 2) (v "p"))) (i 1)

def input := mul (mul (.pow firstAffine (v "m")) (.pow secondAffine (v "n"))) (.pow quadratic (v "p"))
def result := add (mul (mul (v "x") input) (inv ν)) (v "I1")
def shiftedProduct (m n p : Expr) : Expr := mul (mul (.pow firstAffine m) (.pow secondAffine n)) (.pow quadratic p)

def residual := mul (inv ν)
  (add (add (mul (mul (v "m") (v "d")) (shiftedProduct (add (v "m") (i (-1))) (v "n") (v "p")))
    (mul (mul (v "n") (v "f")) (shiftedProduct (v "m") (add (v "n") (i (-1))) (v "p"))))
    (mul (mul (v "p") (add (mul (i 2) (v "a")) (mul (v "b") (v "x"))))
      (shiftedProduct (v "m") (v "n") (add (v "p") (i (-1))))))

def rewrite : CalculusRule := { rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction with
  result := result
  integrals := [("I1", residual)]
  conditions := [.ne ν (i 0)] }

private theorem raw_degree_identity {𝕜 : Type} [Field 𝕜]
    {a b c d e f g x m n p : 𝕜} (hU : d+e*x ≠ 0) (hV : f+g*x ≠ 0) (hQ : a+b*x+c*x^2 ≠ 0) :
    1 + x*(m*e*(d+e*x)⁻¹ + n*g*(f+g*x)⁻¹ + p*(b+c*(2*x))*(a+b*x+c*x^2)⁻¹) +
      (m*d*(d+e*x)⁻¹ + n*f*(f+g*x)⁻¹ + p*(2*a+b*x)*(a+b*x+c*x^2)⁻¹) = m+n+2*p+1 := by
  calc
    _ = 1 + m*((d+e*x)*(d+e*x)⁻¹) + n*((f+g*x)*(f+g*x)⁻¹) + (2*p)*((a+b*x+c*x^2)*(a+b*x+c*x^2)⁻¹) := by ring
    _ = _ := by simp [hU, hV, hQ]; ring

private theorem rewrite_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rewrite.conditions rewrite.body rewrite.result rewrite.integrals := by
  refine L.reduction_holds (derivative% rewrite) rfl (by decide) fun env hc x hF => ?_
  simp only [rewrite, rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction,
    result, residual, input, shiftedProduct, firstAffine, secondAffine, quadratic, ν] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false, Function.update_of_ne, Function.update_self,
    IsDifferentiableTerm, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
    or_false, or_true, true_or, not_false_eq_true, true_and, and_true, zpow_neg_one,
    residual, shiftedProduct, input, firstAffine, secondAffine, quadratic, ν]
  read_rule
  obtain ⟨⟨hu, hv⟩, hq⟩ := hF
  have hu0 := L.pow.ne_zero _ _ hu
  have hv0 := L.pow.ne_zero _ _ hv
  have hq0 := L.pow.ne_zero _ _ hq
  have hu' := L.pow.defined_of_eq_add_int (-1) hu (by simp : env "m" + -1 = env "m" + ((-1 : ℤ) : 𝕜))
  have hv' := L.pow.defined_of_eq_add_int (-1) hv (by simp : env "n" + -1 = env "n" + ((-1 : ℤ) : 𝕜))
  have hq' := L.pow.defined_of_eq_add_int (-1) hq (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))
  refine ⟨⟨hc, ⟨⟨⟨hu', hv⟩, hq⟩, ⟨hu, hv'⟩, hq⟩, ⟨hu, hv⟩, hq'⟩, ⟨⟨⟨⟨hu, hv⟩, hq⟩, hc⟩, ?_⟩⟩
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  rw [L.pow.pow_eq_pow_mul_zpow (-1) hu0 (by simp : m + -1 = m + ((-1 : ℤ) : 𝕜)),
    L.pow.pow_eq_pow_mul_zpow (-1) hv0 (by simp : n + -1 = n + ((-1 : ℤ) : 𝕜)),
    L.pow.pow_eq_pow_mul_zpow (-1) hq0 (by simp : p + -1 = p + ((-1 : ℤ) : 𝕜))]
  simp only [zpow_neg_one]
  generalize P.pow (d+e*x) m = A
  generalize P.pow (f+g*x) n = B
  generalize P.pow (a+b*x+c*x^2) p = C
  calc
    _ = (A*B*C) * (m+n+2*p+1)⁻¹ *
        (1 + x*(m*e*(d+e*x)⁻¹ + n*g*(f+g*x)⁻¹ + p*(b+c*(2*x))*(a+b*x+c*x^2)⁻¹) +
          (m*d*(d+e*x)⁻¹ + n*f*(f+g*x)⁻¹ + p*(2*a+b*x)*(a+b*x+c*x^2)⁻¹)) := by ring
    _ = _ := by rw [raw_degree_identity hu0 hv0 hq0, mul_assoc, inv_mul_cancel₀ hc, mul_one]

end AffineQuadraticDegree

open AffineQuadraticDegree

/-- Differentiate `x` times the integrand. Subtracting the leading-degree contribution lowers
at least one exponent in each summand of the residual. -/
def rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:90"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.body
  result := result
  integrals := [("I1", residual)]
  independent := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #90: reduction by degree without an integer test"
  provenance := rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction.provenance

theorem rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_real :
    rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_complex :
    rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .complex :=
  rewrite_holds InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule014TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]


/-- Differentiate `x` times the integrand. Subtracting the leading-degree contribution lowers
at least one exponent in each summand of the residual. -/
def rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree : CalculusRule where
  id := "integration.rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:147"
  shape := .antiderivRec; x := "x"
  body := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.body
  result := result
  integrals := [("I1", residual)]
  independent := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.independent
  conditions := [.ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)]
  priority := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.priority
  description := "RUBI 1.2.1.3 #147: reduction by degree without an integer test"
  provenance := rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction.provenance

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_real :
    rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .real .real env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

theorem rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree_holds_complex :
    rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.HoldsForAllExponents .complex :=
  rewrite_holds InterpretationLaws.complex

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" ∨ k = "p" then 1/2 else if k = "b" then 2 else 1
    AllConditionsHold .complex .complex env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.conditions ∧
      TermIsDefined .complex .complex env rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree.body := by
  norm_num [rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReductionByDegree, rubi01_02_01_03Rule085TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined,
    DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]

end OSR.Rubi
