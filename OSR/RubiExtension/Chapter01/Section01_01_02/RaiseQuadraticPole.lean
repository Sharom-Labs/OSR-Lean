module

public import OSR.FractionalPower.PrincipalValues.Statement
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # Raise the exponent at a simple quadratic binomial root

The scaled derivative of the boundary term has a constant coefficient at the
root of the chosen binomial. Subtracting it leaves a multiple of that binomial,
without dividing by any power sum at infinity.
-/
namespace OSR.RubiExtension.RaiseQuadraticPole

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
abbrev quadU := add (v "a") (mul (v "b") xx)
abbrev quadV := add (v "c") (mul (v "d") xx)
abbrev quadW := add (v "e") (mul (v "f") xx)
abbrev Δ := sub (mul (v "b") (v "c")) (mul (v "a") (v "d"))
abbrev Γ := sub (mul (v "b") (v "e")) (mul (v "a") (v "f"))
abbrev shiftedV := add Δ (mul (v "d") quadU)
abbrev shiftedW := add Γ (mul (v "f") quadU)
abbrev denom := mul (mul (mul (mul (i (-2)) (v "a")) (shift (v "p"))) Δ) Γ
abbrev invDenom := pwr denom (i (-1))
abbrev factor := mul (pwr (v "b") two) invDenom
abbrev residualFactor := mul (i (-1)) invDenom
abbrev product (m p q r : Expr) := mul (mul (mul (pwr x m) (pwr quadU p)) (pwr quadV q)) (pwr quadW r)
abbrev body := product (v "m") (v "p") (v "q") (v "r")
abbrev boundary := mul factor (product (shift (v "m")) (shift (v "p")) (shift (v "q")) (shift (v "r")))
abbrev weight := add
  (sub (mul (add (shift (v "m")) (mul two (shift (v "p")))) (mul shiftedV shiftedW))
    (mul (mul (mul two (v "a")) (shift (v "p")))
      (add (add (mul (v "d") Γ) (mul (v "f") Δ)) (mul (mul (v "d") (v "f")) quadU))))
  (mul (mul two (sub quadU (v "a")))
    (add (mul (mul (v "d") (shift (v "q"))) shiftedW) (mul (mul (v "f") (shift (v "r"))) shiftedV)))
abbrev residual := mul weight (product (v "m") (shift (v "p")) (v "q") (v "r"))
abbrev conditions : List Condition :=
  [.gt (i (-1)) (v "p"), .ne (v "b") (i 0), .ne (v "a") (i 0), .ne Δ (i 0), .ne Γ (i 0)]

/-- Raise the negative order at the chosen binomial, without lowering the other two orders. -/
def rubiExtension01_01_02RaiseQuadraticPole : CalculusRule where
  id := "integration.rubiExtension01_01_02RaiseQuadraticPole"
  shape := .antiderivRec
  x := "x"
  body := body
  result := add boundary (mul residualFactor (v "I1"))
  integrals := [("I1", residual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q", "r"]
  priority := 900000
  description := "Raise a negative order at a nonzero, unshared quadratic binomial root"
  provenance := ⟨.derived, []⟩

/-- Division of the boundary derivative by the chosen quadratic factor. -/
theorem quadratic_pole_weight_identity {K : Type*} [CommRing K] (a b c d e f m p q r t : K) :
    let u := a+b*t
    let v := c+d*t
    let w := e+f*t
    let δ := b*c-a*d
    let γ := b*e-a*f
    let shiftedV := δ+d*u
    let shiftedW := γ+f*u
    let D := (m+1)*u*v*w + 2*t*(b*(p+1)*v*w+d*(q+1)*u*w+f*(r+1)*u*v)
    let R := ((m+1)+2*(p+1))*(shiftedV*shiftedW)-2*a*(p+1)*(d*γ+f*δ+d*f*u) +
      2*(u-a)*(d*(q+1)*shiftedW+f*(r+1)*shiftedV)
    b^2*D = -2*a*(p+1)*δ*γ + u*R := by
  dsimp
  ring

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
  let δ := b*c-a*d
  let γ := b*e-a*f
  let k := (-2)*a*(p+1)*δ*γ
  let D := (m+1)*u t*v₁ t*w t + 2*t^2*(b*(p+1)*v₁ t*w t + d*(q+1)*u t*w t + f*(r+1)*u t*v₁ t)
  let R := ((m+1)+2*(p+1))*((δ+d*u t)*(γ+f*u t))-2*a*(p+1)*(d*γ+f*δ+d*f*u t) +
    2*(u t-a)*(d*(q+1)*(γ+f*u t)+f*(r+1)*(δ+d*u t))
  let F := P.pow t m * P.pow (u t) p * P.pow (v₁ t) q * P.pow (w t) r
  have hp : p+1 ≠ 0 := order _ (by simpa [exprValue, p] using hc.1.2.2)
  have ha : a ≠ 0 := by simpa [exprValue, a] using hc.2.2.1.2.2
  have hd : δ ≠ 0 := by simpa [exprValue, δ, a, b, c, d] using hc.2.2.2.1.2.2
  have hf : γ ≠ 0 := by simpa [exprValue, γ, a, b, e, f] using hc.2.2.2.2.1.2.2
  have hk : k ≠ 0 := by dsimp [k]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hp) hd) hf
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
    · simp; ring
  have dX := hasDerivAt_pow_add_one L.pow hm₀ (hasDerivAt_id t)
  have dU := hasDerivAt_pow_add_one L.pow hu₀ (hquad a b)
  have dV := hasDerivAt_pow_add_one L.pow hv₀ (hquad c d)
  have dW := hasDerivAt_pow_add_one L.pow hw₀ (hquad e f)
  have hA : HasDerivAt (fun z => (b^2*k⁻¹) * (P.pow z (m+1) * P.pow (u z) (p+1) *
      P.pow (v₁ z) (q+1) * P.pow (w z) (r+1))) (b^2*k⁻¹*(F*D)) t := by
    refine (((dX.fun_mul dU).fun_mul dV).fun_mul dW |>.const_mul _).congr_deriv ?_
    simp only [id_eq, L.pow.pow_add_one m (L.pow.ne_zero _ _ hm₀),
      L.pow.pow_add_one p (L.pow.ne_zero _ _ hu₀), L.pow.pow_add_one q (L.pow.ne_zero _ _ hv₀),
      L.pow.pow_add_one r (L.pow.ne_zero _ _ hw₀), F, D]
    ring
  have hD : b^2*D = k + u t*R := quadratic_pole_weight_identity a b c d e f m p q r (t^2)
  refine ⟨b^2*k⁻¹*(F*D), ?_, L.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [exprValue, Function.update, L.pow.pow_two, L.pow.pow_neg_one,
      a,b,c,d,e,f,k,δ,γ,u,v₁,w,m,p,q,r] using hA
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two]
    exact ⟨⟨⟨ha, hp⟩, hd⟩, hf⟩ |> fun h => ⟨h, ⟨⟨hm₁, hu₁⟩, hv₁⟩, hw₁⟩
  · simpa [TermIsDefined, exprValue, Expr.closed, Function.update, k,δ,γ,a,b,c,d,e,f,p] using hk
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two]
    exact ⟨⟨⟨hm₀, hu₁⟩, hv₀⟩, hw₀⟩
  · suffices b^2*k⁻¹*(F*D) + (-1)*k⁻¹ * (R * (P.pow t m * P.pow (u t) (p+1) * P.pow (v₁ t) q * P.pow (w t) r)) = F by
      simpa [exprValue, Function.update, L.pow.pow_two, L.pow.pow_neg_one,
        a,b,c,d,e,f,k,δ,γ,u,v₁,w,m,p,q,r,R,F] using this
    rw [L.pow.pow_add_one p (L.pow.ne_zero _ _ hu₀)]
    have he : P.pow t m * (P.pow (u t) p * u t) * P.pow (v₁ t) q * P.pow (w t) r = F*u t := by
      dsimp [F]; ring
    rw [he]
    field_simp [hk]
    linear_combination F*hD

theorem rubiExtension01_01_02RaiseQuadraticPole_holds_real :
    rubiExtension01_01_02RaiseQuadraticPole.HoldsForAllExponents .real := by
  apply extension_holds InterpretationLaws.real
  intro p hp
  change p < -1 at hp
  exact fun h => (ne_of_lt hp) (by linarith)

theorem rubiExtension01_01_02RaiseQuadraticPole_holds_complex :
    rubiExtension01_01_02RaiseQuadraticPole.HoldsForAllExponents .complex := by
  refine .of_off_all_cuts (by decide) ?_
  apply extension_holds InterpretationLaws.complex
  intro p hp h
  have he : p = -1 := by linear_combination h
  subst p
  simp [FieldInterpretation.complex] at hp

end OSR.RubiExtension.RaiseQuadraticPole
