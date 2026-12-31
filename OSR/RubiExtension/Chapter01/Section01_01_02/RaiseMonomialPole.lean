module

public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.FractionalPower.QuadraticToolkit
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Raise the order of the monomial at zero -/
namespace OSR.RubiExtension.RaiseMonomialPole

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev sub := Expr.app2 .sub
abbrev pwr := Expr.pow
abbrev i := Expr.int
abbrev one := i 1
abbrev two := i 2
abbrev shift (p : Expr) := add p one
abbrev xx := pwr x two
abbrev U := add (v "a") (mul (v "b") xx)
abbrev V := add (v "c") (mul (v "d") xx)
abbrev W := add (v "e") (mul (v "f") xx)
abbrev denom := mul (mul (mul (shift (v "m")) (v "a")) (v "c")) (v "e")
abbrev invDenom := pwr denom (i (-1))
abbrev residualFactor := mul (i (-1)) invDenom
abbrev product (m p q r : Expr) := mul (mul (mul (pwr x m) (pwr U p)) (pwr V q)) (pwr W r)
abbrev body := product (v "m") (v "p") (v "q") (v "r")
abbrev boundary := mul invDenom (product (shift (v "m")) (shift (v "p")) (shift (v "q")) (shift (v "r")))
abbrev weight := add
  (mul (shift (v "m")) (add (add (mul (mul (v "b") V) W)
    (mul (mul (v "a") (v "d")) W)) (mul (mul (v "a") (v "c")) (v "f"))))
  (mul two (add (add (mul (mul (mul (v "b") (shift (v "p"))) V) W)
    (mul (mul (mul (v "d") (shift (v "q"))) U) W)) (mul (mul (mul (v "f") (shift (v "r"))) U) V)))
abbrev residual := mul weight (product (add (v "m") two) (v "p") (v "q") (v "r"))
abbrev conditions : List Condition :=
  [.gt (i (-1)) (v "m"), .ne (v "a") (i 0), .ne (v "c") (i 0), .ne (v "e") (i 0)]

/-- Removing the top pole at zero does not deepen a pole at any other root. -/
def rubiExtension01_01_02RaiseMonomialPole : CalculusRule where
  id := "integration.rubiExtension01_01_02RaiseMonomialPole"
  shape := .antiderivRec
  x := "x"
  body := body
  result := add boundary (mul residualFactor (v "I1"))
  integrals := [("I1", residual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q", "r"]
  priority := 900001
  description := "Raise the order of a monomial pole distinct from the binomial roots"
  provenance := ⟨.derived, []⟩

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem extension_holds (L : InterpretationLaws I P)
    (order : ∀ p : K, I.lt p (-1) → p + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" conditions body
      (add boundary (mul residualFactor (v "I1"))) [("I1", residual)] := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"; let m := env "m"; let p := env "p"
  let q := env "q"; let r := env "r"
  let u (z : K) := a+b*z^2
  let v₁ (z : K) := c+d*z^2
  let w (z : K) := e+f*z^2
  let k := (m+1)*a*c*e
  let Q := b*(p+1)*v₁ t*w t + d*(q+1)*u t*w t + f*(r+1)*u t*v₁ t
  let D := (m+1)*u t*v₁ t*w t + 2*t^2*Q
  let R := (m+1)*(b*v₁ t*w t+a*d*w t+a*c*f)+2*Q
  let F := P.pow t m * P.pow (u t) p * P.pow (v₁ t) q * P.pow (w t) r
  have hm : m+1 ≠ 0 := order _ (by simpa [exprValue, m] using hc.1.2.2)
  have ha : a ≠ 0 := by simpa [exprValue, a] using hc.2.1.2.2
  have hc' : c ≠ 0 := by simpa [exprValue, c] using hc.2.2.1.2.2
  have he : e ≠ 0 := by simpa [exprValue, e] using hc.2.2.2.1.2.2
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hm ha) hc') he
  have hm₀ : P.powDefined t m := by
    simpa [exprValue, Expr.closed, Function.update, m] using hF.1.1.1.2.2
  have hu₀ : P.powDefined (u t) p := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, u, a, b, p] using hF.1.1.2.2.2
  have hv₀ : P.powDefined (v₁ t) q := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, v₁, c, d, q] using hF.1.2.2.2
  have hw₀ : P.powDefined (w t) r := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, w, e, f, r] using hF.2.2.2
  have hm₁ := L.pow.defined_add_one hm₀
  have hu₁ := L.pow.defined_add_one hu₀
  have hv₁ := L.pow.defined_add_one hv₀
  have hw₁ := L.pow.defined_add_one hw₀
  have hquad (A B : K) : HasDerivAt (fun z : K => A+B*z^2) (2*B*t) t := by
    convert ((hasDerivAt_id t).fun_pow 2 |>.const_mul B).const_add A using 1
    · rfl
    · simp <;> ring
  have dX := hasDerivAt_pow_add_one L.pow hm₀ (hasDerivAt_id t)
  have dU := hasDerivAt_pow_add_one L.pow hu₀ (hquad a b)
  have dV := hasDerivAt_pow_add_one L.pow hv₀ (hquad c d)
  have dW := hasDerivAt_pow_add_one L.pow hw₀ (hquad e f)
  have hA : HasDerivAt (fun z => k⁻¹ * (P.pow z (m+1) * P.pow (u z) (p+1) *
      P.pow (v₁ z) (q+1) * P.pow (w z) (r+1))) (k⁻¹*(F*D)) t := by
    refine (((dX.fun_mul dU).fun_mul dV).fun_mul dW |>.const_mul _).congr_deriv ?_
    simp only [id_eq, L.pow.pow_add_one m (L.pow.ne_zero _ _ hm₀),
      L.pow.pow_add_one p (L.pow.ne_zero _ _ hu₀), L.pow.pow_add_one q (L.pow.ne_zero _ _ hv₀),
      L.pow.pow_add_one r (L.pow.ne_zero _ _ hw₀), F, D, Q]
    ring
  have hm₂ := L.pow.defined_add_two hm₀
  have hD : D = k + t^2*R := by dsimp [D,k,R,Q,u,v₁,w]; ring
  refine ⟨k⁻¹*(F*D), ?_, L.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [exprValue, Function.update, L.pow.pow_two, L.pow.pow_neg_one,
      a,b,c,d,e,f,k,u,v₁,w,m,p,q,r] using hA
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two]
    exact ⟨⟨⟨⟨hm, ha⟩, hc'⟩, he⟩, ⟨⟨⟨hm₁, hu₁⟩, hv₁⟩, hw₁⟩⟩
  · simpa [TermIsDefined, exprValue, Expr.closed, Function.update, k,a,c,e,m] using hk
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two]
    exact ⟨⟨⟨hm₂, hu₀⟩, hv₀⟩, hw₀⟩
  · suffices k⁻¹*(F*D) + (-1)*k⁻¹ * (R * (P.pow t (m+2) * P.pow (u t) p * P.pow (v₁ t) q * P.pow (w t) r)) = F by
      simpa [exprValue, Function.update, L.pow.pow_two, L.pow.pow_neg_one,
        a,b,c,d,e,f,k,u,v₁,w,m,p,q,r,R,F,Q] using this
    have hShift : P.pow t (m+2) = P.pow t m * t^2 := by
      simpa using L.pow.pow_add_int t m 2 (L.pow.ne_zero _ _ hm₀)
    rw [hShift]
    have heq : P.pow t m * t^2 * P.pow (u t) p * P.pow (v₁ t) q * P.pow (w t) r = F*t^2 := by
      dsimp [F]; ring
    rw [heq]
    field_simp [hk]
    linear_combination F*hD

theorem rubiExtension01_01_02RaiseMonomialPole_holds_real :
    rubiExtension01_01_02RaiseMonomialPole.HoldsForAllExponents .real := by
  apply extension_holds InterpretationLaws.real
  intro p hp
  change p < -1 at hp
  exact fun h => (ne_of_lt hp) (by linarith)

theorem rubiExtension01_01_02RaiseMonomialPole_holds_complex :
    rubiExtension01_01_02RaiseMonomialPole.HoldsForAllExponents .complex := by
  refine .of_off_all_cuts (by decide) ?_
  apply extension_holds InterpretationLaws.complex
  intro p hp h
  have he : p = -1 := by linear_combination h
  subst p
  simp [FieldInterpretation.complex] at hp

end OSR.RubiExtension.RaiseMonomialPole
