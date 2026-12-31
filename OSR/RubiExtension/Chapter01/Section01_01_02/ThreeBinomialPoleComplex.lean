module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.RubiExtension.Toolkit.ThreeRadicalQuotient
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # The third-kind moment of three quadratic radicals over ℂ, for any intercepts that are not 0 -/
namespace OSR.RubiExtension.ThreeBinomialPoleComplex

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
/-- `a (c+d x²)/(c (a+b x²))`, which is `1` at `x = 0`. -/
abbrev normalizedV := mul (mul (v "a") quadV) (inv (mul (v "c") quadU))
/-- `a (e+f x²)/(e (a+b x²))`, which is `1` at `x = 0`. -/
abbrev normalizedW := mul (mul (v "a") quadW) (inv (mul (v "e") quadU))
abbrev factor := mul (mul (mul (v "a") (root quadV)) (root normalizedW))
  (inv (mul (mul (v "c") (root quadW)) (root normalizedV)))
abbrev childV := add (i 1) (neg (mul (mul (add (mul (v "b") (v "c")) (neg (mul (v "a") (v "d")))) (sq x)) (inv (v "c"))))
abbrev childW := add (i 1) (neg (mul (mul (add (mul (v "b") (v "e")) (neg (mul (v "a") (v "f")))) (sq x)) (inv (v "e"))))
abbrev residual := mul (sq x) (inv (mul (mul (add (i 1) (neg (mul (v "b") (sq x)))) (root childV)) (root childW)))

/-- The roots of the two normalized radicands jump where a radicand is a negative real or 0, so these points
are left out (`offCutComplex`), besides those where the integrand itself has no derivative. There are no
conditions on the signs or the differences of the parameters. -/
def rubiExtension01_01_02ThreeBinomialPoleComplex : CalculusRule where
  id := "integration.rubiExtension01_01_02ThreeBinomialPoleComplex"
  shape := .antiderivSubst
  x := "x"
  body := body
  result := mul factor (v "I1")
  integrals := [("I1", residual)]
  substs := [("I1", mul x (inv (root quadU)))]
  conditions := [.ne (v "a") (i 0), .ne (v "c") (i 0), .ne (v "e") (i 0)]
  independent := ["a", "b", "c", "d", "e", "f"]
  offCutComplex := [normalizedV, normalizedW]
  priority := 900027
  description := "Third-kind moment of three quadratic radicals with normalized intercepts"
  provenance := ⟨.derived, []⟩

theorem rubiExtension01_01_02ThreeBinomialPoleComplex_holds_complex :
    rubiExtension01_01_02ThreeBinomialPoleComplex.HoldsForAllExponentsWithHeads [] .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning])
    (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    all_goals simp only [rubiExtension01_01_02ThreeBinomialPoleComplex] at hc hF ⊢
    all_goals read_rule at hc hF ⊢
    all_goals generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
    all_goals obtain ⟨ha, hc, he⟩ := hc
    all_goals have hA :=
        (InterpretationLawsNearPoint.complexWithHeads E).eventually_quadratic_radicand_ne_zero (hF.mono fun w h => h.1.1.1) ha
    · exact hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun w => w ^ 2) (k := a) (m := c)
        (p := -1 * (b * c - a * d)) (a := a) (b := b) (c := c) (d := d) (x₀ := 0) (x₁ := 1)
        (hasNonzeroDerivativeNear_square t) hc (hA.mono fun w h => h.2.2) (by ring) (by ring) (by simpa using ha)
    · exact hasNonzeroDerivativeNear_or_mem_slitPlane_linear_ratio (s := fun w => w ^ 2) (k := a) (m := e)
        (p := -1 * (b * e - a * f)) (a := a) (b := b) (c := e) (d := f) (x₀ := 0) (x₁ := 1)
        (hasNonzeroDerivativeNear_square t) he (hA.mono fun w h => h.2.2) (by ring) (by ring) (by simpa using ha)
  let L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor _ (by decide)
    (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E _ _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubiExtension01_01_02ThreeBinomialPoleComplex] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  obtain ⟨ha, hc, he⟩ := hc
  have rd {u : ℂ} (h : u ∈ Complex.slitPlane) := rootDefined_complex_of_mem_slitPlane E h
  have H := OSR.RubiExtension.Toolkit.three_radical_quotient_moment L (.complexWithHeads E) (a := a) (b := b) (c := c)
    (d := d) (e := e) (f := f) (t := t) (μ := a * c⁻¹) (ν := a * e⁻¹)
    (q₁ := fun w => a * (c + d * w ^ 2) * (c * (a + b * w ^ 2))⁻¹)
    (q₂ := fun w => a * (e + f * w ^ 2) * (e * (a + b * w ^ 2))⁻¹) ha (mul_ne_zero ha (inv_ne_zero hc))
    (mul_ne_zero ha (inv_ne_zero he)) (fun w => by rw [mul_inv]; ring) (fun w => by rw [mul_inv]; ring)
    (hF.mono fun w h => ⟨⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2⟩, h.1.2, rd h.2.1, rd h.2.2⟩)
  dsimp only at H
  let ρ := fun u => (FieldInterpretation.complex.withHeadInterpretation E).root u 2
  refine ⟨a * ρ (c + d * t ^ 2) * ρ (a * (e + f * t ^ 2) * (e * (a + b * t ^ 2))⁻¹) *
    (c * ρ (e + f * t ^ 2) * ρ (a * (c + d * t ^ 2) * (c * (a + b * t ^ 2))⁻¹))⁻¹, fun w => a * ((a + b * w ^ 2) *
    (FieldInterpretation.complex.withHeadInterpretation E).root (a + b * w ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [hF, H] with w h ⟨hy, hκ, hU, y2, ⟨r1, r2⟩, hv⟩
  have quot (p q : ℂ) (hp : p ≠ 0) : 1 + -1 * ((b * p + -1 * (a * q)) * (w ^ 2 * (a + b * w ^ 2)⁻¹) * p⁻¹) =
      a * (p + q * w ^ 2) * (p * (a + b * w ^ 2))⁻¹ := by field_simp; ring
  have one : 1 + -1 * (b * (w ^ 2 * (a + b * w ^ 2)⁻¹)) = a * (a + b * w ^ 2)⁻¹ := by field_simp; ring
  have one' : 1 - b * (w ^ 2 * (a + b * w ^ 2)⁻¹) = a * (a + b * w ^ 2)⁻¹ := by field_simp; ring
  have rU := left_ne_zero_of_mul (left_ne_zero_of_mul h.1.2)
  have rW := right_ne_zero_of_mul h.1.2
  have scale (p q r s : ℂ) : a * p * q * (c * r * s)⁻¹ = a * c⁻¹ * (p * q * (r * s)⁻¹) := by
    simp only [mul_inv]; ring
  simp only [y2, quot c d hc, quot e f he, one, one', scale, ρ] at hv ⊢
  refine ⟨⟨⟨h.1.1.1.1, rU⟩, hy⟩, ⟨?_, by rw [hκ]⟩, ?_, hv⟩
  · exact ⟨⟨h.1.1.1.2, ⟨mul_ne_zero he hU, rd h.2.2⟩⟩, ⟨h.1.1.2, ⟨mul_ne_zero hc hU, rd h.2.1⟩⟩,
      mul_ne_zero (mul_ne_zero hc rW) r1⟩
  · exact ⟨⟨⟨hc, rd h.2.1⟩, he, rd h.2.2⟩,
      mul_ne_zero (mul_ne_zero (mul_ne_zero ha (inv_ne_zero hU)) r1) r2⟩

end OSR.RubiExtension.ThreeBinomialPoleComplex
