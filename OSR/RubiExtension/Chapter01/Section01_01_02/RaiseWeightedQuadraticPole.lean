module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.ReductionGivenDerivative
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.RubiExtension.Toolkit.WeightedPole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Removing a higher rational pole beneath a symbolic monomial -/
namespace OSR.RubiExtension.RaiseWeightedQuadraticPole

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.RubiExtension.Toolkit

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pwr := Expr.pow
abbrev shift (t : Expr) := add t (i 1)
abbrev U := add (v "a") (mul (v "b") (pwr x (i 2)))
abbrev monomial := pwr (mul (v "g") x) (v "m")
abbrev product (p : Expr) := mul monomial (pwr U p)
abbrev body := product (v "p")
abbrev residual := product (shift (v "p"))
abbrev denominator := mul (mul (i (-2)) (v "a")) (shift (v "p"))
abbrev invDen := pwr denominator (i (-1))
abbrev boundary := mul invDen (mul x residual)
abbrev coefficient := add (shift (v "m")) (mul (i 2) (shift (v "p")))
abbrev residualFactor := mul (mul (i (-1)) invDen) coefficient
abbrev conditions : List Condition := [.gt (i (-1)) (v "p"), .ne (v "a") (i 0)]

def rubiExtension01_01_02RaiseWeightedQuadraticPole : CalculusRule where
  id := "integration.rubiExtension01_01_02RaiseWeightedQuadraticPole"
  shape := .antiderivRec
  x := "x"
  body := body
  result := add boundary (mul residualFactor (v "I1"))
  integrals := [("I1", residual)]
  conditions := conditions
  independent := ["a", "b", "g", "m", "p"]
  priority := 900030
  description := "Remove a higher quadratic pole beneath a symbolic monomial"
  provenance := ⟨.derived, []⟩

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem extension_holds (L : InterpretationLaws I P)
    (order : ∀ p : K, I.lt p (-1) → p+1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" conditions body
      (add boundary (mul residualFactor (v "I1"))) [("I1", residual)] := by
  refine L.reduction_holds_of_given_derivative (by decide) fun env hc t hF => ?_
  let a := env "a"; let b := env "b"; let g := env "g"; let m := env "m"; let p := env "p"
  let u (z : K) := a+b*z^2
  let k := (-2)*a*(p+1)
  let C := (m+1)+2*(p+1)
  let Y := P.pow (g*t) m
  have hp : p+1 ≠ 0 := order _ (by simpa [exprValue,p] using hc.1.2.2)
  have ha : a ≠ 0 := by simpa [exprValue,a] using hc.2.1.2.2
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha) hp
  have hm₀ : P.powDefined (g*t) m := by
    simpa [exprValue,Expr.closed,Function.update,g,m] using hF.1.2.2
  have hu₀ : P.powDefined (u t) p := by
    simpa [exprValue,Expr.closed,Function.update,L.pow.pow_two,u,a,b,p] using hF.2.2.2
  have hu₁ := L.pow.defined_add_one hu₀
  have hquad : HasDerivAt u (2*b*t) t := by
    convert ((hasDerivAt_id t).fun_pow 2 |>.const_mul b).const_add a using 1
    · rfl
    · simp; ring
  have dX := weighted_power_deriv L.pow 1 hm₀
  have dU := hasDerivAt_pow_add_one L.pow hu₀ hquad
  have ht₀ := right_ne_zero_of_mul (L.pow.ne_zero _ _ hm₀)
  have hA : HasDerivAt (fun z => k⁻¹ * (z * (P.pow (g*z) m * P.pow (u z) (p+1))))
      (k⁻¹ * (Y * P.pow (u t) p * (k+u t*C))) t := by
    simp only [Int.cast_one,zpow_one] at dX
    refine ((by simpa only [mul_assoc] using (dX.fun_mul dU).const_mul k⁻¹ : HasDerivAt _ _ t)).congr_deriv ?_
    rw [L.pow.pow_add_one p (L.pow.ne_zero _ _ hu₀)]
    dsimp [Y,C,k,u]
    field_simp [ht₀]
    ring
  refine ⟨k⁻¹ * (Y * P.pow (u t) p * (k+u t*C)), ?_, L.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [exprValue,Function.update,L.pow.pow_two,L.pow.pow_neg_one,a,b,g,m,p,k,C,Y,u] using hA
  · simp [TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,a,b,g,m,p,k,u,hm₀,hu₁,hk,hp,ha]
  · simp [TermIsDefined,exprValue,Expr.closed,Function.update,a,m,p,k,hk,hp,ha]
  · simp [TermIsDefined,exprValue,Expr.closed,Function.update,L.pow.pow_two,a,b,g,m,p,u,hm₀,hu₁]
  · suffices k⁻¹*(Y*P.pow (u t) p*(k+u t*C)) + ((-1)*k⁻¹*C)*(Y*P.pow (u t) (p+1)) = Y*P.pow (u t) p by
      simpa [exprValue,Function.update,L.pow.pow_two,L.pow.pow_neg_one,a,b,g,m,p,k,C,Y,u] using this
    rw [L.pow.pow_add_one p (L.pow.ne_zero _ _ hu₀)]
    field_simp [hk]
    ring

theorem rubiExtension01_01_02RaiseWeightedQuadraticPole_holds_real :
    rubiExtension01_01_02RaiseWeightedQuadraticPole.HoldsForAllExponents .real := by
  apply extension_holds InterpretationLaws.real
  intro p hp
  change p < -1 at hp
  exact fun h => (ne_of_lt hp) (by linarith)

theorem rubiExtension01_01_02RaiseWeightedQuadraticPole_holds_complex :
    rubiExtension01_01_02RaiseWeightedQuadraticPole.HoldsForAllExponents .complex := by
  refine .of_off_all_cuts (by decide) ?_
  apply extension_holds InterpretationLaws.complex
  intro p hp h
  have he : p = -1 := by linear_combination h
  subst p
  simp [FieldInterpretation.complex] at hp

end OSR.RubiExtension.RaiseWeightedQuadraticPole
