module

public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.RubiExtension.Chapter01.Section01_01_02.RaiseQuadraticPole
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.FractionalPower.QuadraticToolkit
import OSR.FractionalPower.PrincipalValues.Transfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Raise the exponent at a simple root in the unweighted product

The scaled derivative of the boundary term has a constant coefficient at the
root of the chosen binomial. Subtracting it leaves a multiple of that binomial,
without dividing by any power sum at infinity.
-/
namespace OSR.RubiExtension.RaiseUnweightedQuadraticPole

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
abbrev Δ := sub (mul (v "b") (v "c")) (mul (v "a") (v "d"))
abbrev Γ := sub (mul (v "b") (v "e")) (mul (v "a") (v "f"))
abbrev M := add Δ (mul (v "d") U)
abbrev N := add Γ (mul (v "f") U)
abbrev denom := mul (mul (mul (mul (i (-2)) (v "a")) (shift (v "p"))) Δ) Γ
abbrev invDenom := pwr denom (i (-1))
abbrev factor := mul (pwr (v "b") two) invDenom
abbrev residualFactor := mul (i (-1)) invDenom
abbrev product (p q r : Expr) := mul (mul (pwr U p) (pwr V q)) (pwr W r)
abbrev body := product (v "p") (v "q") (v "r")
abbrev boundary := mul factor (mul x (product (shift (v "p")) (shift (v "q")) (shift (v "r"))))
abbrev weight := add
  (sub (mul (add one (mul two (shift (v "p")))) (mul M N))
    (mul (mul (mul two (v "a")) (shift (v "p")))
      (add (add (mul (v "d") Γ) (mul (v "f") Δ)) (mul (mul (v "d") (v "f")) U))))
  (mul (mul two (sub U (v "a")))
    (add (mul (mul (v "d") (shift (v "q"))) N) (mul (mul (v "f") (shift (v "r"))) M)))
abbrev residual := mul weight (product (shift (v "p")) (v "q") (v "r"))
abbrev conditions : List Condition :=
  [.gt (i (-1)) (v "p"), .ne (v "b") (i 0), .ne (v "a") (i 0), .ne Δ (i 0), .ne Γ (i 0)]

/-- Raise the negative order at the chosen binomial, without lowering the other two orders. -/
def rubiExtension01_01_02RaiseUnweightedQuadraticPole : CalculusRule where
  id := "integration.rubiExtension01_01_02RaiseUnweightedQuadraticPole"
  shape := .antiderivRec
  x := "x"
  body := body
  result := add boundary (mul residualFactor (v "I1"))
  integrals := [("I1", residual)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "p", "q", "r"]
  priority := 900005
  description := "Raise a negative order at a nonzero, unshared quadratic binomial root"
  provenance := ⟨.derived, []⟩

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem extension_holds (L : InterpretationLaws I P)
    (order : ∀ p : K, I.lt p (-1) → p + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" conditions body
      (add boundary (mul residualFactor (v "I1"))) [("I1", residual)] := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"; let p := env "p"
  let q := env "q"; let r := env "r"
  let u (z : K) := a+b*z^2
  let v₁ (z : K) := c+d*z^2
  let w (z : K) := e+f*z^2
  let δ := b*c-a*d
  let γ := b*e-a*f
  let k := (-2)*a*(p+1)*δ*γ
  let D := u t*v₁ t*w t + 2*t^2*(b*(p+1)*v₁ t*w t + d*(q+1)*u t*w t + f*(r+1)*u t*v₁ t)
  let R := (1+2*(p+1))*((δ+d*u t)*(γ+f*u t))-2*a*(p+1)*(d*γ+f*δ+d*f*u t) +
    2*(u t-a)*(d*(q+1)*(γ+f*u t)+f*(r+1)*(δ+d*u t))
  let F := P.pow (u t) p * P.pow (v₁ t) q * P.pow (w t) r
  have hp : p+1 ≠ 0 := order _ (by simpa [exprValue, p] using hc.1.2.2)
  have ha : a ≠ 0 := by simpa [exprValue, a] using hc.2.2.1.2.2
  have hd : δ ≠ 0 := by simpa [exprValue, δ, a, b, c, d] using hc.2.2.2.1.2.2
  have hf : γ ≠ 0 := by simpa [exprValue, γ, a, b, e, f] using hc.2.2.2.2.1.2.2
  have hk : k ≠ 0 := by dsimp [k]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) hp) hd) hf
  have hu₀ : P.powDefined (u t) p := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, u, a, b, p] using hF.1.1.2.2
  have hv₀ : P.powDefined (v₁ t) q := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, v₁, c, d, q] using hF.1.2.2.2
  have hw₀ : P.powDefined (w t) r := by
    simpa [exprValue, Expr.closed, Function.update, L.pow.pow_two, w, e, f, r] using hF.2.2.2
  have hu₁ := L.pow.defined_add_one hu₀
  have hv₁ := L.pow.defined_add_one hv₀
  have hw₁ := L.pow.defined_add_one hw₀
  have dU := hasDerivAt_pow_add_one L.pow hu₀ (hasDerivAt_add_mul_sq a b t)
  have dV := hasDerivAt_pow_add_one L.pow hv₀ (hasDerivAt_add_mul_sq c d t)
  have dW := hasDerivAt_pow_add_one L.pow hw₀ (hasDerivAt_add_mul_sq e f t)
  have hA : HasDerivAt (fun z => (b^2*k⁻¹) * (z * (P.pow (u z) (p+1) *
      P.pow (v₁ z) (q+1) * P.pow (w z) (r+1)))) (b^2*k⁻¹*(F*D)) t := by
    refine (((hasDerivAt_id t).fun_mul ((dU.fun_mul dV).fun_mul dW)).const_mul _).congr_deriv ?_
    simp only [id_eq, L.pow.pow_add_one p (L.pow.ne_zero _ _ hu₀),
      L.pow.pow_add_one q (L.pow.ne_zero _ _ hv₀), L.pow.pow_add_one r (L.pow.ne_zero _ _ hw₀), F, D]
    ring
  have hD : b^2*D = k + u t*R := by
    simpa only [zero_add,one_mul] using RaiseQuadraticPole.quadratic_pole_weight_identity a b c d e f 0 p q r (t^2)
  refine ⟨b^2*k⁻¹*(F*D), ?_, L.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [exprValue, Function.update, L.pow.pow_two, L.pow.pow_neg_one,
      a,b,c,d,e,f,k,δ,γ,u,v₁,w,p,q,r] using hA
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two]
    exact ⟨⟨⟨ha, hp⟩, hd⟩, hf⟩ |> fun h => ⟨h, ⟨hu₁, hv₁⟩, hw₁⟩
  · simpa [TermIsDefined, exprValue, Expr.closed, Function.update, k,δ,γ,a,b,c,d,e,f,p] using hk
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update, L.pow.pow_two]
    exact ⟨⟨hu₁, hv₀⟩, hw₀⟩
  · suffices b^2*k⁻¹*(F*D) + (-1)*k⁻¹ * (R * (P.pow (u t) (p+1) * P.pow (v₁ t) q * P.pow (w t) r)) = F by
      simpa [exprValue, Function.update, L.pow.pow_two, L.pow.pow_neg_one,
        a,b,c,d,e,f,k,δ,γ,u,v₁,w,p,q,r,R,F] using this
    rw [L.pow.pow_add_one p (L.pow.ne_zero _ _ hu₀)]
    have he : (P.pow (u t) p * u t) * P.pow (v₁ t) q * P.pow (w t) r = F*u t := by
      dsimp [F]; ring
    rw [he]
    field_simp [hk]
    linear_combination F*hD

theorem rubiExtension01_01_02RaiseUnweightedQuadraticPole_holds_real :
    rubiExtension01_01_02RaiseUnweightedQuadraticPole.HoldsForAllExponents .real := by
  apply extension_holds InterpretationLaws.real
  intro p hp
  change p < -1 at hp
  exact fun h => (ne_of_lt hp) (by linarith)

theorem rubiExtension01_01_02RaiseUnweightedQuadraticPole_holds_complex :
    rubiExtension01_01_02RaiseUnweightedQuadraticPole.HoldsForAllExponents .complex := by
  refine .of_off_all_cuts (by decide) ?_
  apply extension_holds InterpretationLaws.complex
  intro p hp h
  have he : p = -1 := by linear_combination h
  subst p
  simp [FieldInterpretation.complex] at hp

end OSR.RubiExtension.RaiseUnweightedQuadraticPole
