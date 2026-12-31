module

public import OSR.Toolkit.LinearCombination
public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.RubiExtension.Toolkit.SquareNormalization
import OSR.RubiExtension.Toolkit.EvenConic
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.UniqueSquareRoots
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SqrtRatioCut
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-! # Rational chart for one half-order binomial with positive intercept -/
namespace OSR.RubiExtension.QuadraticConic

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev v := Expr.var
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev sub := Expr.app2 .sub
abbrev pwr := Expr.pow
abbrev i := Expr.int
abbrev two := i 2
abbrev inverse (t : Expr) := pwr t (i (-1))
abbrev half := inverse two
abbrev root (t : Expr) := Expr.app2 .root t two
abbrev xx (t : Expr) := pwr t two
abbrev U (t : Expr) := add (v "a") (mul (v "b") (xx t))
abbrev V (t : Expr) := add (v "c") (mul (v "d") (xx t))
abbrev W (t : Expr) := add (v "e") (mul (v "f") (xx t))
abbrev pHalf := add (v "p") half
abbrev alpha := root (v "a")
abbrev den := sub (i 1) (mul (v "b") (xx x))
abbrev chart := mul x (inverse (add (root (U x)) alpha))
abbrev back := mul (mul (mul two alpha) x) (inverse den)
abbrev product (t p : Expr) := mul (mul (mul (pwr t (v "m")) (pwr (U t) p)) (pwr (V t) (v "q"))) (pwr (W t) (v "r"))
abbrev body := product x (v "p")
abbrev residual := mul (mul two (inverse den)) (product back pHalf)
abbrev result := v "I1"
abbrev conditions : List Condition := [.gt (v "a") (i 0), .int (v "m"), .int pHalf, .int (v "q"), .int (v "r")]

/-- Send one nonintegral half-order and otherwise integral powers to a
rational integrand. No secant singularity at the original intercept. -/
def rubiExtension01_01_02QuadraticConic : CalculusRule where
  id := "integration.rubiExtension01_01_02QuadraticConic"
  shape := .antiderivSubst
  x := "x"
  body := body
  result := result
  integrals := [("I1", residual)]
  substs := [("I1", chart)]
  conditions := conditions
  independent := ["a", "b", "c", "d", "e", "f", "m", "p", "q", "r"]
  priority := 900010
  description := "Rationalize a positive-intercept quadratic radical of half-integral order"
  provenance := ⟨.derived, []⟩

private theorem extension_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P)
    (plus : ∀ {a u : K}, I.lt 0 a → I.rootDefined u 2 → u ≠ 0 → I.root u 2 + I.root a 2 ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" conditions body result [("I1", residual)] [("I1", chart)] := by
  intro env hcs t hF
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let e := env "e"; let f := env "f"; let m := env "m"; let p := env "p"
  let q := env "q"; let r := env "r"
  let u (z : K) := a+b*z^2
  let w₁ (z : K) := c+d*z^2
  let w₂ (z : K) := e+f*z^2
  let α := I.root a 2
  let Y (z : K) := I.root (u z) 2
  let g (z : K) := z/(Y z+α)
  let D (z : K) := 1-b*z^2
  let X (z : K) := 2*α*z/D z
  let R (z : K) := P.pow z m * P.pow (u z) (p+2⁻¹) * P.pow (w₁ z) q * P.pow (w₂ z) r
  have hc := L.allConditionsHold_of_conditions hcs
  have ha : I.lt 0 a := by simpa [exprValue, a] using hc.1.2.2
  obtain ⟨j,hj⟩ : ∃ j : ℤ, p+2⁻¹ = j := by
    simpa [exprValue, p, L.pow.pow_neg_one] using hc.2.2.1.2
  obtain ⟨ha₀, ha₁⟩ := L.root_of_pos a ha
  have hα := L.root_ne_zero ha₀ ha₁
  have hαsq : α^2 = a := L.root_sq a ha₀
  have hbody (z : K) (h : TermIsDefined I P (Function.update env "x" z) body) :
      P.powDefined z m ∧ P.powDefined (u z) p ∧ P.powDefined (w₁ z) q ∧ P.powDefined (w₂ z) r := by
    exact ⟨by simpa [exprValue, Expr.closed, Function.update,m] using h.1.1.1.2.2,
      by simpa [exprValue, Expr.closed, Function.update,L.pow.pow_two,u,a,b,p] using h.1.1.2.2.2,
      by simpa [exprValue, Expr.closed, Function.update,L.pow.pow_two,w₁,c,d,q] using h.1.2.2.2,
      by simpa [exprValue, Expr.closed, Function.update,L.pow.pow_two,w₂,e,f,r] using h.2.2.2⟩
  have hbody' := hF.mono fun z hz => hbody z ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hz)
  have hchart (z : K) : exprValue I P (Function.update env "x" z) chart = g z := by
    simp [chart, exprValue, Function.update, L.pow.pow_two, L.pow.pow_neg_one, div_eq_mul_inv, g,Y,α,u,a,b]
  have hres (z : K) : exprValue I P (Function.update env "x" z) residual = (2*R (X z))/D z := by
    simp only [residual, product, back, den, xx, U, V, W, root, alpha, pHalf, half, inverse, x, two, i, v, add, sub, mul, pwr,
      exprValue, Function.update, L.pow.pow_two, L.pow.pow_neg_one]
    simp [R, X, D, div_eq_mul_inv, α,u,w₁,w₂,a,b,c,d,e,f,m,p,q,r]
    ring
  obtain ⟨hm, hp, hq, hr⟩ := hbody'.self_of_nhds
  have hu := L.pow.ne_zero _ _ hp
  have hrt := L.root_of_half (u t) p j hp hj
  have hY := L.root_ne_zero hrt hu
  have hplus := plus ha hrt hu
  have hsq : Y t^2 = α^2+b*t^2 := by rw [hαsq]; exact L.root_sq (u t) hrt
  have hU' : HasDerivAt u (2*b*t) t := by
    convert (((hasDerivAt_id t).fun_pow 2).const_mul b).const_add a using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, show 2-1=1 by decide, pow_one, mul_one]
      ring
  have hY' : HasDerivAt Y (b*t/Y t) t := by
    have H := L.pow.hasDerivAt_comp_div (L.root_pow (u t) (2⁻¹) hrt hu) hU'
    refine (H.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hbody'] with z hz
      exact (L.pow_half _ (L.pow.ne_zero _ _ hz.2.1)).symm
    · rw [L.pow_half _ hu]
      change 2⁻¹ * Y t * (2*b*t) / u t = b*t/Y t
      rw [← show Y t^2 = u t from L.root_sq _ hrt]
      have hY₀ : Y t ≠ 0 := hY
      field_simp [hY₀]
  obtain ⟨hD, hX, -, hg⟩ := OSR.RubiExtension.Toolkit.even_conic_chart (Y := Y) (b := b) (x := t) hα hY hplus hsq hY'
  change D (g t) ≠ 0 at hD
  have hgX : X (g t) = t := hX.symm
  have hsub : substitutedValueAtWithPowers I P env [("I1", chart)] "x" "I1" t = g t := by
    change evalWithPowers I P (Function.update env "x" t) chart = g t
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, hchart]
  refine ⟨?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · intro k hk
    simp only [List.mem_singleton] at hk
    subst k
    refine ⟨?_, ?_⟩
    · filter_upwards [hbody'] with z hz j hj'
      have hj' : chart = j := Option.some.inj hj'
      subst j
      apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
      have hz₀ := L.pow.ne_zero _ _ hz.2.1
      have hzrt := L.root_of_half (u z) p _ hz.2.1 hj
      have hzplus := plus ha hzrt hz₀
      simp [chart, TermIsDefined, exprValue, Function.update,Expr.closed,L.pow.pow_two, a,b,u] at hzrt hzplus ha₀ ⊢
      exact ⟨⟨hzrt, ha₀⟩, hzplus⟩
    · rw [hsub]
      have hC : ContinuousAt X (g t) := by
        apply ContinuousAt.div _ _ hD
        · fun_prop
        · dsimp [D]; fun_prop
      have he : P.powDefined (u t) (p+2⁻¹) := L.pow.defined_of_eq_add_int j
        (L.pow.int_defined (u t) 0 hu) (by simpa using hj)
      have hM := hC.eventually (hgX ▸ L.pow.defined_nhds _ _ hm)
      have hP := ((show Continuous u by dsimp [u]; fun_prop).continuousAt.comp hC).eventually
        (hgX ▸ L.pow.defined_nhds _ _ he)
      have hQ := ((show Continuous w₁ by dsimp [w₁]; fun_prop).continuousAt.comp hC).eventually
        (hgX ▸ L.pow.defined_nhds _ _ hq)
      have hR := ((show Continuous w₂ by dsimp [w₂]; fun_prop).continuousAt.comp hC).eventually
        (hgX ▸ L.pow.defined_nhds _ _ hr)
      have hD' := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne hD
      filter_upwards [hM, hP, hQ, hR, hD'] with z hm' hp' hq' hr' hd'
      apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
      simp [residual, back, den, TermIsDefined, exprValue, Function.update, Expr.closed, L.pow.pow_two,
        L.pow.pow_neg_one, X,D, u,w₁,w₂, div_eq_mul_inv,α,a,b,c,d,e,f,m,p,q,r] at hm' hp' hq' hr' hd' ha₀ ⊢
      exact ⟨hd', ⟨⟨⟨⟨⟨ha₀, hd'⟩, hm'⟩, ⟨⟨ha₀, hd'⟩, hp'⟩⟩, ⟨⟨ha₀, hd'⟩, hq'⟩⟩, ⟨⟨ha₀, hd'⟩, hr'⟩⟩⟩
  · have H := hΦ ("I1", residual) (by simp)
    rw [hsub, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, hres, hgX] at H
    have hh := OSR.RubiExtension.Toolkit.even_conic_rational_terminal (Y := Y) (b := b) (x := t) hα hY hplus hsq hY' H
    have hpow : P.pow (u t) p = P.pow (u t) (p+2⁻¹)/Y t := by
      have h := OSR.RubiExtension.Toolkit.half_order_numerator L (j-1) (u := u t)
      have hpe : p = 2⁻¹ + ((j-1 : ℤ) : K) := by
        push_cast
        have ht : (2 : K)⁻¹ + 2⁻¹ = 1 := by field_simp; norm_num
        linear_combination hj - ht
      rw [← hpe] at h
      rw [hj,L.pow.pow_int]
      simpa [Y] using (h hp).2.2
    have hval (z : K) := (L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" z) chart).1.trans (hchart z)
    convert hh using 1
    · funext z
      change Φ "I1" (evalWithPowers I P (Function.update env "x" z) chart) = Φ "I1" (g z)
      rw [hval]
    · rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      simp [body, product, exprValue,Function.update,L.pow.pow_two, R,u,w₁,w₂,a,b,c,d,e,f,m,p,q,r,hpow]
      ring

theorem rubiExtension01_01_02QuadraticConic_holds_real :
    rubiExtension01_01_02QuadraticConic.HoldsForAllExponents .real := by
  refine extension_holds InterpretationLaws.real fun {a u} ha hu _ => ?_
  exact (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg u) (Real.sqrt_pos.mpr ha)).ne'

theorem rubiExtension01_01_02QuadraticConic_holds_complex :
    rubiExtension01_01_02QuadraticConic.HoldsForAllExponents .complex := by
  refine .of_off_all_cuts (by decide) (extension_holds InterpretationLaws.complex fun {a u} ha hu hn h => ?_)
  have hr := InterpretationLaws.complex.root_of_pos a ha
  have h₁ := complex_sqrt_re_pos (mem_slitPlane_of_rootDefined_of_root_ne_zero (E := .none) hu (InterpretationLaws.complex.root_ne_zero hu hn))
  have h₂ := complex_sqrt_re_pos (mem_slitPlane_of_rootDefined_of_root_ne_zero (E := .none) hr.1 (InterpretationLaws.complex.root_ne_zero hr.1 hr.2))
  have he := congrArg Complex.re h
  change (ComplexFunctions.sqrt u + ComplexFunctions.sqrt a).re = 0 at he
  rw [Complex.add_re] at he
  exact (add_pos h₁ h₂).ne' he

end OSR.RubiExtension.QuadraticConic
