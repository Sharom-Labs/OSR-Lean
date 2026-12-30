module

public import OSR.Toolkit.AffineQuadraticReciprocals
public import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.ReductionGivenDerivative
public import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Raise an affine power at a common quadratic root

At a shared root, `e² Q = A B` where `A = d + e x` and
`B = b e - c d + c e x`. Keep the original power `Q^p`; use the
factorization only in the logarithmic derivative. A point where the source
powers are regular cannot be a zero of `B` on the moving chart.
-/

namespace OSR.Toolkit.RaisingAtSharedQuadraticRoot

open OSR.Calculus OSR.FractionalPower
abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul

abbrev z := Expr.int
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev m := v "m"
abbrev p := v "p"
abbrev x := v "x"
abbrev affine := add d (mul e x)
abbrev quad := add (add a (mul b x)) (mul c (.pow x (z 2)))
abbrev rootTest : Condition := .eq (add (add (mul c (.pow d (z 2))) (mul (mul (mul (z (-1)) b) d) e)) (mul a (.pow e (z 2)))) (z 0)
abbrev secondFactor := add (add (mul b e) (mul (mul (z (-1)) c) d)) (mul (mul c e) x)

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

abbrev affineValue (d e x : 𝕜) := d + e*x
abbrev quadraticValue (a b c x : 𝕜) := a + b*x + c*x^2
abbrev quadraticSlope (b c x : 𝕜) := b + 2*c*x
abbrev secondFactorValue (b c d e x : 𝕜) := b*e - c*d + c*e*x

omit [CharZero 𝕜] in
/-- The common-root polynomial is exactly the error in the affine factorization. -/
theorem common_root_factor {a b c d e : 𝕜} (hr : c*d^2 - b*d*e + a*e^2 = 0) (t : 𝕜) :
    e^2 * quadraticValue a b c t = affineValue d e t * secondFactorValue b c d e t := by
  dsimp [affineValue, quadraticValue, secondFactorValue]
  linear_combination hr

/-- Definedness of the original powers excludes zeros of the complementary
    affine factor, and its logarithmic derivative follows by differentiating
    the factorization. -/
theorem logarithmic_derivative_at_shared_root {a b c d e t : 𝕜}
    (he : e ≠ 0) (hroot : c*d^2 - b*d*e + a*e^2 = 0)
    (hA : affineValue d e t ≠ 0) (hQ : quadraticValue a b c t ≠ 0) :
    secondFactorValue b c d e t ≠ 0 ∧
    quadraticSlope b c t / quadraticValue a b c t =
      e / affineValue d e t + (c*e) / secondFactorValue b c d e t := by
  have h := common_root_factor hroot t
  have hB : secondFactorValue b c d e t ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h
    exact (mul_ne_zero (pow_ne_zero _ he) hQ) h
  refine ⟨hB, ?_⟩
  have h' : e^2 * quadraticSlope b c t =
      e*secondFactorValue b c d e t + affineValue d e t*(c*e) := by
    dsimp [quadraticSlope, secondFactorValue, affineValue]
    ring
  generalize affineValue d e t = A at hA h h' ⊢
  generalize secondFactorValue b c d e t = B at hB h h' ⊢
  generalize quadraticValue a b c t = Q at hQ h ⊢
  generalize quadraticSlope b c t = S at h' ⊢
  field_simp [hA, hB, hQ]
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  linear_combination h' * (A * B) -
    h * (e * B + A * (c * e))

/-- The derivative of `A^(m+1) Q^p` in the moving chart. Only the affine
    power is shifted; the branch of the quadratic power is unchanged. -/
theorem derivative_of_raised_product (K : PowerDerivativeLaws I P) {a b c d e m p t : 𝕜}
    (he : e ≠ 0) (hroot : c*d^2 - b*d*e + a*e^2 = 0)
    (hA : P.powDefined (affineValue d e t) m) (hQ : P.powDefined (quadraticValue a b c t) p) :
    HasDerivAt (fun u => P.pow (affineValue d e u) (m+1) * P.pow (quadraticValue a b c u) p)
      (e*(m+p+1) * (P.pow (affineValue d e t) m * P.pow (quadraticValue a b c t) p) +
        p*(c*e)/secondFactorValue b c d e t *
          (P.pow (affineValue d e t) (m+1) * P.pow (quadraticValue a b c t) p)) t := by
  have hA0 := K.ne_zero _ _ hA
  have hQ0 := K.ne_zero _ _ hQ
  obtain ⟨hB, hlog⟩ := logarithmic_derivative_at_shared_root he hroot hA0 hQ0
  have dQ : HasDerivAt (quadraticValue a b c) (quadraticSlope b c t) t := hasDerivAt_trinomial a b c t
  have H := hasDerivAt_linear_pow_mul_pow K 1 0 hA hQ dQ
    (by norm_num : m + 1 = m + (1 : ℤ)) (by norm_num : p = p + (0 : ℤ))
  refine H.congr_deriv ?_
  simp only [zpow_one, zpow_zero, mul_one]
  change P.pow (affineValue d e t) m * P.pow (quadraticValue a b c t) p * affineValue d e t *
    ((m + 1) * e / affineValue d e t + p * quadraticSlope b c t / quadraticValue a b c t) = _
  rw [mul_div_assoc p, hlog, K.pow_add_one m hA0]
  generalize affineValue d e t = A at hA0 ⊢
  generalize secondFactorValue b c d e t = B at hB ⊢
  field_simp [hA0, hB]
  ring

abbrev raisedProduct := mul (.pow affine (add m (z 1))) (.pow quad p)
abbrev unraisedProduct := mul (.pow affine m) (.pow quad p)
abbrev rate := mul e (add (add m p) (z 1))
abbrev inverseRate := Expr.pow rate (z (-1))
abbrev complementaryRate := mul (mul p (mul c e)) (.pow secondFactor (z (-1)))
abbrev boundary (W : Expr) := mul (mul inverseRate W) raisedProduct
abbrev residual (W W' : Expr) := mul (mul inverseRate (add W' (mul W complementaryRate))) raisedProduct
abbrev conditions : List Condition := [rootTest, .ne rate (z 0)]

/-- A weight is read from the source without changing its original expression. -/
def ReadsWeight (W W' F : Expr) : Prop := ∀ env : String → 𝕜, ∀ t : 𝕜,
  let r := Function.update env "x" t
  TermIsDefined I P r F →
    TermIsDefined I P r W ∧ TermIsDefined I P r W' ∧ TermIsDefined I P r unraisedProduct ∧
    exprValue I P r F = exprValue I P r W * exprValue I P r unraisedProduct ∧
    HasDerivAt (fun x => exprValue I P (Function.update env "x" x) W) (exprValue I P r W') t

/-- One integration by parts, with the derivative of any additional weight
    in the residual. Neither the quadratic order nor its power base is changed. -/
theorem weighted_reduction (L : InterpretationLaws I P) {F W W' : Expr}
    (hclean : containsNoIntegral ["I1"] W = true) (hW : ReadsWeight (I := I) (P := P) W W' F) :
    ReductionHoldsForAllExponents I P "x" conditions F
      (add (boundary W) (mul (z (-1)) (v "I1"))) [("I1", residual W W')] := by
  refine L.reduction_holds_of_given_derivative ⟨by decide, ?_, by decide⟩ fun env hs t ht => ?_
  · simpa [boundary, containsNoIntegral, Expr.varList] using hclean
  obtain ⟨hw, hw', hF, hval, hDW⟩ := hW env t ht
  let A := affineValue (env "d") (env "e")
  let Q := quadraticValue (env "a") (env "b") (env "c")
  let B := secondFactorValue (env "b") (env "c") (env "d") (env "e")
  let R := env "e" * (env "m" + env "p" + 1)
  have hA : P.powDefined (A t) (env "m") := by
    simpa [A, affineValue, exprValue, Function.update] using hF.1.2.2
  have hQ : P.powDefined (Q t) (env "p") := by
    simpa [Q, quadraticValue, exprValue, Function.update] using hF.2.2.2
  have hs' : env "c"*env "d"^2 - env "b"*env "d"*env "e" + env "a"*env "e"^2 = 0 ∧ R ≠ 0 := by
    obtain ⟨hh, hR, _⟩ := hs
    simp [rootTest, rate, ConditionHolds, TermIsDefined, exprValue, Expr.closed, R] at hh hR
    exact ⟨by linear_combination hh, mul_ne_zero hR.1 hR.2⟩
  obtain ⟨hr, hR⟩ := hs'
  have he : env "e" ≠ 0 := left_ne_zero_of_mul hR
  have hB := (logarithmic_derivative_at_shared_root he hr (L.pow.ne_zero _ _ hA) (L.pow.ne_zero _ _ hQ)).1
  have hA' := L.pow.defined_add_one hA
  have hpow : TermIsDefined I P (Function.update env "x" t) raisedProduct := by
    have ha : P.powDefined (env "d" + env "e" * t) (env "m" + 1) := hA'
    have hq : P.powDefined (env "a" + env "b" * t + env "c" * t^2) (env "p") := hQ
    simp [raisedProduct, TermIsDefined, Expr.closed, exprValue, Function.update, ha, hq]
  have hcomp : TermIsDefined I P (Function.update env "x" t) complementaryRate := by
    simpa [complementaryRate, secondFactor, TermIsDefined, Expr.closed, exprValue, Function.update, B,
      secondFactorValue, sub_eq_add_neg] using hB
  have hrate : TermIsDefined I P (Function.update env "x" t) inverseRate := by
    simpa [inverseRate, rate, R, TermIsDefined, Expr.closed, exprValue, Function.update] using hR
  have dbase := derivative_of_raised_product L.pow he hr hA hQ
  let D := R⁻¹ * (exprValue I P (Function.update env "x" t) W' *
      (P.pow (A t) (env "m"+1) * P.pow (Q t) (env "p")) +
    exprValue I P (Function.update env "x" t) W *
      (R * (P.pow (A t) (env "m") * P.pow (Q t) (env "p")) +
        env "p"*(env "c"*env "e")/(B t)*(P.pow (A t) (env "m"+1) * P.pow (Q t) (env "p"))))
  refine ⟨D, ?_, ?_, ⟨⟨⟨hrate, hw⟩, hpow⟩, trivial, ⟨⟨hrate, hw', hw, hcomp⟩, hpow⟩⟩, ?_⟩
  · have H := (hDW.fun_mul dbase).const_mul R⁻¹
    simpa [D, boundary, raisedProduct, inverseRate, rate, R, A, Q, affineValue, quadraticValue, exprValue,
      Function.update, mul_assoc] using H
  · simpa [exprValue] using hasDerivAt_const t (-1 : 𝕜)
  · rw [hval]
    let w := exprValue I P (Function.update env "x" t) W
    let w' := exprValue I P (Function.update env "x" t) W'
    let F := P.pow (A t) (env "m") * P.pow (Q t) (env "p")
    let G := P.pow (A t) (env "m"+1) * P.pow (Q t) (env "p")
    let k := env "p" * (env "c" * env "e") / B t
    have alg : R⁻¹ * (w' * G + w * (R * F + k * G)) + (-1) * ((R⁻¹ * (w' + w * k)) * G) = w * F := by
      generalize R = j at hR ⊢
      field_simp [hR] <;> ring
    simpa [D, residual, unraisedProduct, raisedProduct, complementaryRate, secondFactor, inverseRate,
      rate, exprValue, Function.update, R, A, B, Q, affineValue, quadraticValue, secondFactorValue,
      w, w', F, G, k, sub_eq_add_neg, div_eq_mul_inv] using alg

abbrev result (W : Expr) := add (boundary W) (mul (z (-1)) (v "I1"))

/-- The unweighted source is left in the order used by the rule statement. -/
theorem unweighted_reduction (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions unraisedProduct
      (result (z 1)) [("I1", residual (z 1) (z 0))] := by
  refine weighted_reduction L (by decide) ?_
  intro env t ht hF
  exact ⟨trivial, trivial, hF, by simp [exprValue], by simpa [exprValue] using hasDerivAt_const t (1 : 𝕜)⟩

abbrev numerator := add (v "f") (mul (v "g") x)
abbrev affineWeightedSource := mul (mul (.pow affine m) numerator) (.pow quad p)

/-- The affine numerator need not have a nonzero slope or be nonzero at the source point. -/
theorem affine_weighted_reduction (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" conditions affineWeightedSource
      (result numerator) [("I1", residual numerator (v "g"))] := by
  refine weighted_reduction L (by decide) ?_
  intro env t ht hF
  refine ⟨hF.1.2, trivial, ⟨hF.1.1, hF.2⟩, ?_, ?_⟩
  · simp only [exprValue]
    ring
  · simpa [ht, exprValue, Function.update] using hasDerivAt_line (env "f") (env "g") t

omit [CharZero 𝕜] in
/-- Remove a shared affine denominator by lowering the original quadratic
    power one step. This does not require taking powers of either factor. -/
theorem cancel_affine_denominator (K : PowerDerivativeLaws I P) {a b c d e p t : 𝕜}
    (he : e ≠ 0) (hr : c*d^2 - b*d*e + a*e^2 = 0)
    (hQ : P.powDefined (quadraticValue a b c t) p) (hA : affineValue d e t ≠ 0) :
    P.pow (quadraticValue a b c t) p / affineValue d e t =
      (e^2)⁻¹ * (secondFactorValue b c d e t * P.pow (quadraticValue a b c t) (p - 1)) := by
  have h := common_root_factor hr t
  rw [K.pow_eq_sub_one_mul p (K.ne_zero _ _ hQ)]
  generalize affineValue d e t = A at hA h ⊢
  field_simp [he, hA]
  linear_combination P.pow (quadraticValue a b c t) (p - 1) * h

end OSR.Toolkit.RaisingAtSharedQuadraticRoot
