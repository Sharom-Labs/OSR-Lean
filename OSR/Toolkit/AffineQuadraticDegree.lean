module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Degree reduction for two affine powers times a quadratic power

For `F = U^m V^n Q^p`, use the derivative of `x F` and subtract its leading-degree contribution
`(m + n + 2p + 1) F`. The three remainder terms lower one exponent each. This argument also
works when the quadratic has no linear term, and when any leading coefficient is zero.
-/

namespace OSR.Toolkit.AffineQuadraticDegree
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev v := Expr.var
abbrev i := Expr.int
abbrev inv (a : Expr) := Expr.pow a (.int (-1))
def firstAffine := add (v "d") (mul (v "e") (v "x"))
def secondAffine := add (v "f") (mul (v "g") (v "x"))
def quadratic (binomial : Bool) :=
  add (if binomial then v "a" else add (v "a") (mul (v "b") (v "x"))) (mul (v "c") (.pow (v "x") (i 2)))
def ν := add (add (add (v "m") (v "n")) (mul (i 2) (v "p"))) (i 1)

def input (binomial : Bool) := mul (mul (.pow firstAffine (v "m")) (.pow secondAffine (v "n"))) (.pow (quadratic binomial) (v "p"))
def result (binomial : Bool) := add (mul (mul (v "x") (input binomial)) (inv ν)) (v "I1")
def shiftedProduct (binomial : Bool) (m n p : Expr) : Expr := mul (mul (.pow firstAffine m) (.pow secondAffine n)) (.pow (quadratic binomial) p)

def residual (binomial : Bool) := mul (inv ν)
  (add (add (mul (mul (v "m") (v "d")) (shiftedProduct binomial (add (v "m") (i (-1))) (v "n") (v "p")))
    (mul (mul (v "n") (v "f")) (shiftedProduct binomial (v "m") (add (v "n") (i (-1))) (v "p"))))
    (mul (mul (v "p") (if binomial then mul (i 2) (v "a") else add (mul (i 2) (v "a")) (mul (v "b") (v "x"))))
      (shiftedProduct binomial (v "m") (v "n") (add (v "p") (i (-1))))))

private def rewrite (binomial : Bool) : CalculusRule where
  id := ""; shape := .antiderivRec; x := "x"
  body := input binomial
  result := result binomial
  integrals := [("I1", residual binomial)]
  conditions := [.ne ν (i 0)]
  independent := ["d", "e", "m", "f", "g", "n", "a", "b", "c", "p"]
  description := "Degree reduction template"
  priority := 0
  provenance := {method := .derived, sources := []}

private theorem raw_degree_identity {𝕜 : Type} [Field 𝕜]
    {a b c d e f g x m n p : 𝕜} (hU : d+e*x ≠ 0) (hV : f+g*x ≠ 0) (hQ : a+b*x+c*x^2 ≠ 0) :
    1 + x*(m*e*(d+e*x)⁻¹ + n*g*(f+g*x)⁻¹ + p*(b+c*(2*x))*(a+b*x+c*x^2)⁻¹) +
      (m*d*(d+e*x)⁻¹ + n*f*(f+g*x)⁻¹ + p*(2*a+b*x)*(a+b*x+c*x^2)⁻¹) = m+n+2*p+1 := by
  calc
    _ = 1 + m*((d+e*x)*(d+e*x)⁻¹) + n*((f+g*x)*(f+g*x)⁻¹) + (2*p)*((a+b*x+c*x^2)*(a+b*x+c*x^2)⁻¹) := by ring
    _ = _ := by simp [hU, hV, hQ]; ring

theorem holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (binomial : Bool) :
    ReductionHoldsForAllExponents I P "x" [.ne ν (i 0)] (input binomial) (result binomial) [("I1", residual binomial)] := by
  cases binomial
  case' false =>
    refine L.reduction_holds (derivative% (rewrite false)) rfl (by decide) fun env hc x hF => ?_
  case' true =>
    refine L.reduction_holds (derivative% (rewrite true)) rfl (by decide) fun env hc x hF => ?_
  all_goals
    simp only [rewrite, ite_true, ite_false, Bool.false_eq_true,
      result, residual, input, shiftedProduct, firstAffine, secondAffine, quadratic, ν] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false, Function.update_of_ne, Function.update_self,
      IsDifferentiableTerm, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, or_true, true_or, not_false_eq_true, true_and, and_true, zpow_neg_one,
      residual, shiftedProduct, input, firstAffine, secondAffine, quadratic, ν, ite_true, ite_false, Bool.false_eq_true]
    read_rule
    obtain ⟨⟨hu, hv⟩, hq⟩ := hF
    have hu0 := L.pow.ne_zero _ _ hu
    have hv0 := L.pow.ne_zero _ _ hv
    have hq0 := L.pow.ne_zero _ _ hq
    have hu' := L.pow.defined_of_eq_add_int (-1) hu (by simp : env "m" + -1 = env "m" + ((-1 : ℤ) : 𝕜))
    have hv' := L.pow.defined_of_eq_add_int (-1) hv (by simp : env "n" + -1 = env "n" + ((-1 : ℤ) : 𝕜))
    have hq' := L.pow.defined_of_eq_add_int (-1) hq (by simp : env "p" + -1 = env "p" + ((-1 : ℤ) : 𝕜))
    refine ⟨⟨hc, ⟨⟨⟨hu', hv⟩, hq⟩, ⟨hu, hv'⟩, hq⟩, ⟨hu, hv⟩, hq'⟩, ⟨⟨⟨⟨hu, hv⟩, hq⟩, hc⟩, ?_⟩⟩
    generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e,
      env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
    rw [L.pow.pow_eq_pow_mul_zpow (-1) hu0 (by simp : m + -1 = m + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hv0 (by simp : n + -1 = n + ((-1 : ℤ) : 𝕜)),
      L.pow.pow_eq_pow_mul_zpow (-1) hq0 (by simp : p + -1 = p + ((-1 : ℤ) : 𝕜))]
    simp only [zpow_neg_one]
  swap
  · generalize env "b" = b at *
    generalize P.pow (d+e*x) m = A
    generalize P.pow (f+g*x) n = B
    generalize P.pow (a+b*x+c*x^2) p = C
    calc
      _ = (A*B*C) * (m+n+2*p+1)⁻¹ *
          (1 + x*(m*e*(d+e*x)⁻¹ + n*g*(f+g*x)⁻¹ + p*(b+c*(2*x))*(a+b*x+c*x^2)⁻¹) +
            (m*d*(d+e*x)⁻¹ + n*f*(f+g*x)⁻¹ + p*(2*a+b*x)*(a+b*x+c*x^2)⁻¹)) := by ring
      _ = _ := by rw [raw_degree_identity hu0 hv0 hq0, mul_assoc, inv_mul_cancel₀ hc, mul_one]

  · generalize P.pow (d+e*x) m = A
    generalize P.pow (f+g*x) n = B
    generalize P.pow (a+c*x^2) p = C
    have h := raw_degree_identity (b := 0) (m := m) (n := n) (p := p) hu0 hv0 (by simpa using hq0)
    simp only [zero_mul, add_zero, zero_add] at h
    calc
      _ = (A*B*C) * (m+n+2*p+1)⁻¹ *
          (1 + x*(m*e*(d+e*x)⁻¹ + n*g*(f+g*x)⁻¹ + p*(c*(2*x))*(a+c*x^2)⁻¹) +
            (m*d*(d+e*x)⁻¹ + n*f*(f+g*x)⁻¹ + p*(2*a)*(a+c*x^2)⁻¹)) := by ring
      _ = _ := by rw [h, mul_assoc, inv_mul_cancel₀ hc, mul_one]

end OSR.Toolkit.AffineQuadraticDegree
