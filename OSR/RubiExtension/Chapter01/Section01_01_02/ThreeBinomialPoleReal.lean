module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.RealCounterexample
import OSR.RubiExtension.Toolkit.ThreeRadicalQuotient
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # The third-kind moment of three quadratic radicals over ℝ, for intercepts of any sign -/
namespace OSR.RubiExtension.ThreeBinomialPoleReal

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev v := Expr.var
abbrev i := Expr.int
abbrev x := v "x"
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev neg (t : Expr) := mul (i (-1)) t
abbrev sq (t : Expr) := Expr.pow t (i 2)
abbrev inv (t : Expr) := Expr.pow t (i (-1))
abbrev root (t : Expr) := Expr.app2 .root t (i 2)
abbrev quadU := add (v "a") (mul (v "b") (sq x))
abbrev quadV := add (v "c") (mul (v "d") (sq x))
abbrev quadW := add (v "e") (mul (v "f") (sq x))
abbrev body := mul (sq x) (inv (mul (mul (root quadU) (root quadV)) (root quadW)))
abbrev factor := mul (mul (root quadV) (root (mul quadW (inv quadU))))
  (inv (mul (root quadW) (root (mul quadV (inv quadU)))))
abbrev childV := add (mul (v "c") (inv (v "a")))
  (mul (add (v "d") (neg (mul (mul (v "b") (v "c")) (inv (v "a"))))) (sq x))
abbrev childW := add (mul (v "e") (inv (v "a")))
  (mul (add (v "f") (neg (mul (mul (v "b") (v "e")) (inv (v "a"))))) (sq x))
abbrev residual := mul (sq x) (inv (mul (mul (add (i 1) (neg (mul (v "b") (sq x)))) (root childV)) (root childW)))

/-- Where the three radicands are positive, so are their quotients: no condition on a sign is needed. The new
radicands are these quotients at `y = x/√(a+b x²)`. At `a = 0` the coordinate `y` would be constant. -/
def rubiExtension01_01_02ThreeBinomialPoleReal : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialPoleReal"
  shape := .antiderivSubst
  x := "x"
  body := body
  result := mul factor (v "I1")
  integrals := [("I1", residual)]
  substs := [("I1", mul x (inv (root quadU)))]
  conditions := [.ne (v "a") (i 0)]
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 900026
  description := "Third-kind moment of three quadratic radicals, relative to the first one"
  provenance := ⟨.derived, []⟩

theorem rubiExtension01_01_02ThreeBinomialPoleReal_holds_real :
    rubiExtension01_01_02ThreeBinomialPoleReal.HoldsForAllExponentsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubiExtension01_01_02ThreeBinomialPoleReal] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have pos (u : ℝ) (h : (FieldInterpretation.real.withHeadInterpretation E).root u 2 ≠ 0) : 0 < u :=
    pos_of_sqrt_ne h
  have hq (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
      (FieldInterpretation.real.withHeadInterpretation E).rootDefined (p * q⁻¹) 2 :=
    (RealCounterexample.real_rootDefined_iff _).2 (mul_pos hp (inv_pos.2 hq)).le
  have hP : ∀ᶠ w in 𝓝 t, 0 < a + b * w ^ 2 ∧ 0 < c + d * w ^ 2 ∧ 0 < e + f * w ^ 2 := hF.mono fun w h =>
    ⟨pos _ (left_ne_zero_of_mul (left_ne_zero_of_mul h.2)), pos _ (right_ne_zero_of_mul (left_ne_zero_of_mul h.2)),
      pos _ (right_ne_zero_of_mul h.2)⟩
  have H := OSR.RubiExtension.Toolkit.three_radical_quotient_moment L (.realWithHeads E) (a := a) (b := b) (c := c)
    (d := d) (e := e) (f := f) (t := t) (μ := 1) (ν := 1) (q₁ := fun w => (c + d * w ^ 2) * (a + b * w ^ 2)⁻¹)
    (q₂ := fun w => (e + f * w ^ 2) * (a + b * w ^ 2)⁻¹) hc one_ne_zero one_ne_zero (fun w => by rw [one_mul])
    (fun w => by rw [one_mul]) (by
      filter_upwards [hF, hP] with w h p
      exact ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2, hq _ _ p.2.1 p.1, hq _ _ p.2.2 p.1⟩)
  dsimp only at H
  let ρ := fun u => (FieldInterpretation.real.withHeadInterpretation E).root u 2
  refine ⟨ρ (c + d * t ^ 2) * ρ ((e + f * t ^ 2) * (a + b * t ^ 2)⁻¹) *
    (ρ (e + f * t ^ 2) * ρ ((c + d * t ^ 2) * (a + b * t ^ 2)⁻¹))⁻¹, fun w => a * ((a + b * w ^ 2) *
    (FieldInterpretation.real.withHeadInterpretation E).root (a + b * w ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, hP, H] with w h p ⟨hy, hκ, hU, y2, ⟨r1, r2⟩, hv⟩
  have quot (p q : ℝ) : p * a⁻¹ + (q + -1 * (b * p * a⁻¹)) * (w ^ 2 * (a + b * w ^ 2)⁻¹) =
      (p + q * w ^ 2) * (a + b * w ^ 2)⁻¹ := by field_simp; ring
  have one : 1 + -1 * (b * (w ^ 2 * (a + b * w ^ 2)⁻¹)) = a * (a + b * w ^ 2)⁻¹ := by field_simp; ring
  have one' : 1 - b * (w ^ 2 * (a + b * w ^ 2)⁻¹) = a * (a + b * w ^ 2)⁻¹ := by field_simp; ring
  have rU := left_ne_zero_of_mul (left_ne_zero_of_mul h.2)
  have rW := right_ne_zero_of_mul h.2
  simp only [y2, quot, one, one', one_mul] at hv ⊢
  refine ⟨⟨⟨h.1.1.1, rU⟩, hy⟩, ⟨?_, hκ⟩, ?_, hv⟩
  · simp only [h.1, hq _ _ p.2.1 p.1, hq _ _ p.2.2 p.1, hU, mul_ne_zero rW r1, not_false_eq_true, and_self]
  · exact ⟨⟨⟨⟨hc, hc⟩, hq _ _ p.2.1 p.1⟩, ⟨hc, hc⟩, hq _ _ p.2.2 p.1⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc (inv_ne_zero hU)) r1) r2⟩

end OSR.RubiExtension.ThreeBinomialPoleReal
