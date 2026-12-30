module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.ReductionGivenDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Lowering the degree at infinity without introducing a pole at zero -/
namespace OSR.RubiExtension.LowerMonomialDegree

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev shift (j : Expr) := add j (i 1)
abbrev xx := pwr x (i 2)
abbrev U := add (v "a") (mul (v "b") xx)
abbrev V := add (v "c") (mul (v "d") xx)
abbrev W := add (v "e") (mul (v "f") xx)
abbrev product (m p q r : Expr) := mul (mul (mul (pwr x m) (pwr U p)) (pwr V q)) (pwr W r)
abbrev body := product (v "m") (v "p") (v "q") (v "r")
abbrev h := add (v "m") (i (-5))
abbrev halfShift (p : Expr) := mul (i 2) (shift p)
abbrev top := add (shift (v "m")) (mul (i 2) (add (add (v "p") (v "q")) (v "r")))
abbrev slopes := mul (mul (v "b") (v "d")) (v "f")
abbrev denom := mul slopes top
abbrev invDenom := pwr denom (i (-1))
abbrev boundary := mul invDenom (product h (shift (v "p")) (shift (v "q")) (shift (v "r")))
abbrev cubicMonomial (a b c : Expr) := mul (mul a b) c
abbrev c₀ := mul h (cubicMonomial (v "a") (v "c") (v "e"))
abbrev c₁ := add (add
  (mul (add h (halfShift (v "p"))) (cubicMonomial (v "b") (v "c") (v "e")))
  (mul (add h (halfShift (v "q"))) (cubicMonomial (v "a") (v "d") (v "e"))))
  (mul (add h (halfShift (v "r"))) (cubicMonomial (v "a") (v "c") (v "f")))
abbrev c₂ := add (add
  (mul (add (add h (halfShift (v "p"))) (halfShift (v "q"))) (cubicMonomial (v "b") (v "d") (v "e")))
  (mul (add (add h (halfShift (v "p"))) (halfShift (v "r"))) (cubicMonomial (v "b") (v "c") (v "f"))))
  (mul (add (add h (halfShift (v "q"))) (halfShift (v "r"))) (cubicMonomial (v "a") (v "d") (v "f")))
abbrev weight := add (add c₀ (mul c₁ xx)) (mul c₂ (pwr x (i 4)))
abbrev residual := mul weight (product (add (v "m") (i (-6))) (v "p") (v "q") (v "r"))
abbrev residualFactor := mul (i (-1)) invDenom
abbrev conditions : List Condition := [.ge (v "m") (i 6), .ne slopes (i 0), .ne top (i 0)]

def rubiExtension01_01_02LowerMonomialDegree : CalculusRule where
  id := "integration.rubiExtension01_01_02LowerMonomialDegree"
  shape := .antiderivRec
  x := "x"
  body := body
  result := add boundary (mul residualFactor (v "I1"))
  integrals := [("I1", residual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q", "r"]
  priority := 900002
  description := "Lower positive monomial degree while preserving all three binomial exponents"
  provenance := ⟨.derived, []⟩

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem extension_holds (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions body
      (add boundary (mul residualFactor (v "I1"))) [("I1", residual)] := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"; let m := env "m"; let p := env "p"
  let q := env "q"; let r := env "r"
  let u (z : K) := a+b*z^2
  let v₁ (z : K) := c+d*z^2
  let w (z : K) := e+f*z^2
  let j := m+(-5)
  let l := m+(-6)
  let k := (b*d*f)*((m+1)+2*(p+q+r))
  let C₀ := j*(a*c*e)
  let C₁ := (j+2*(p+1))*(b*c*e)+(j+2*(q+1))*(a*d*e)+(j+2*(r+1))*(a*c*f)
  let C₂ := (j+2*(p+1)+2*(q+1))*(b*d*e)+(j+2*(p+1)+2*(r+1))*(b*c*f)+
    (j+2*(q+1)+2*(r+1))*(a*d*f)
  let R := C₀+C₁*t^2+C₂*t^4
  let D := j*u t*v₁ t*w t + 2*t^2*(b*(p+1)*v₁ t*w t+d*(q+1)*u t*w t+f*(r+1)*u t*v₁ t)
  let F := P.pow t l * P.pow (u t) p * P.pow (v₁ t) q * P.pow (w t) r
  have hs : b*d*f ≠ 0 := by simpa [exprValue,b,d,f] using hc.2.1.2.2
  have ht : (m+1)+2*(p+q+r) ≠ 0 := by simpa [exprValue,m,p,q,r] using hc.2.2.1.2.2
  have hk : k ≠ 0 := mul_ne_zero hs ht
  have hm₀ : P.powDefined t m := by
    simpa [exprValue, Expr.closed, Function.update, m] using hF.1.1.1.2.2
  have hu₀ : P.powDefined (u t) p := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, u, a, b, p] using hF.1.1.2.2.2
  have hv₀ : P.powDefined (v₁ t) q := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, v₁, c, d, q] using hF.1.2.2.2
  have hw₀ : P.powDefined (w t) r := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, w, e, f, r] using hF.2.2.2
  have hj := L.pow.defined_of_eq_add_int (-5) hm₀ (show j = _ by push_cast; rfl)
  have hl := L.pow.defined_of_eq_add_int (-6) hm₀ (show l = _ by push_cast; rfl)
  have hu₁ := L.pow.defined_add_one hu₀
  have hv₁ := L.pow.defined_add_one hv₀
  have hw₁ := L.pow.defined_add_one hw₀
  have ht₀ := L.pow.ne_zero _ _ hm₀
  have hshift : P.pow t j = P.pow t l * t := by
    have hjl : j = l+1 := by dsimp [j,l]; ring
    rw [hjl,L.pow.pow_add_one _ ht₀]
  have dX : HasDerivAt (fun z => P.pow z j) (j*P.pow t l) t := by
    have he : j-1 = l := by dsimp [j,l]; ring
    rw [← he]
    exact L.pow.deriv _ _ hj
  have dU := hasDerivAt_pow_add_one L.pow hu₀ (hasDerivAt_add_mul_sq a b t)
  have dV := hasDerivAt_pow_add_one L.pow hv₀ (hasDerivAt_add_mul_sq c d t)
  have dW := hasDerivAt_pow_add_one L.pow hw₀ (hasDerivAt_add_mul_sq e f t)
  have hA : HasDerivAt (fun z => k⁻¹*(P.pow z j * P.pow (u z) (p+1) *
      P.pow (v₁ z) (q+1) * P.pow (w z) (r+1))) (k⁻¹*(F*D)) t := by
    refine (((dX.fun_mul dU).fun_mul dV).fun_mul dW |>.const_mul _).congr_deriv ?_
    simp only [hshift, L.pow.pow_add_one p (L.pow.ne_zero _ _ hu₀),
      L.pow.pow_add_one q (L.pow.ne_zero _ _ hv₀), L.pow.pow_add_one r (L.pow.ne_zero _ _ hw₀), F,D]
    ring
  have hD : D = k*t^6 + R := by dsimp [D,k,R,C₀,C₁,C₂,j,u,v₁,w]; ring
  refine ⟨k⁻¹*(F*D), ?_, L.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [exprValue,Function.update,L.pow.pow_two,L.pow.pow_neg_one,a,b,c,d,e,f,k,u,v₁,w,m,p,q,r,j] using hA
  · simp [TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two]
    exact ⟨⟨⟨⟨left_ne_zero_of_mul (left_ne_zero_of_mul hs),right_ne_zero_of_mul (left_ne_zero_of_mul hs)⟩,right_ne_zero_of_mul hs⟩,ht⟩,⟨⟨⟨hj,hu₁⟩,hv₁⟩,hw₁⟩⟩
  · simp [TermIsDefined,exprValue,Expr.closed,Function.update,b,d,f,m,p,q,r,hs,ht]
  · simp [TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two]
    exact ⟨⟨⟨hl,hu₀⟩,hv₀⟩,hw₀⟩
  · have hpow : P.pow t (4:K) = t^4 := by simpa using L.pow.pow_int t 4
    suffices k⁻¹*(F*D) + (-1)*k⁻¹*(R*F) = P.pow t m * P.pow (u t) p * P.pow (v₁ t) q * P.pow (w t) r by
      simpa [exprValue,Function.update,L.pow.pow_two,L.pow.pow_neg_one,hpow,
        a,b,c,d,e,f,k,u,v₁,w,m,p,q,r,j,l,R,C₀,C₁,C₂,F] using this
    have hml : m = l+(6:ℕ) := by dsimp [l]; ring
    rw [L.pow.pow_eq_pow_mul_of_eq_add_nat ht₀ m l 6 hml, hD]
    field_simp [hk]
    dsimp [F]
    ring

theorem rubiExtension01_01_02LowerMonomialDegree_holds_real :
    rubiExtension01_01_02LowerMonomialDegree.HoldsForAllExponents .real := extension_holds InterpretationLaws.real

theorem rubiExtension01_01_02LowerMonomialDegree_holds_complex :
    rubiExtension01_01_02LowerMonomialDegree.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex)

end OSR.RubiExtension.LowerMonomialDegree
