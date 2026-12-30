module

public import OSR.Toolkit.AffineQuadraticReciprocals
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.ConstantAffinePower
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialReduction
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

/-! # Lower the quadratic order without a discriminant or resultant

Differentiate `D^(m+1) W Q^p`, where `D` and `W` are affine and `Q` is
quadratic. Splitting `D Q'` into `2eQ` and an affine remainder cancels its
quadratic term. The only divisor is `e(m+2p+1)`, so the recurrence does not
have a pole at `p = -1` or at a multiple root of `Q`.
-/

namespace OSR.Toolkit.AffineQuadraticOrderLowering

open OSR.Calculus OSR.FractionalPower Filter Topology
open AffineQuadraticReciprocals

abbrev q := quad (v "b")
abbrev dLine := line (v "d") (v "e")
abbrev affineWeight := line (v "f") (v "g")
abbrev order := add (add (v "m") (mul (i 2) (v "p"))) (i 1)
abbrev balance (k : Int) : Condition := .eq (add (add (v "m") (mul (i 2) (v "p"))) (i k)) (i 0)
abbrev divisor := mul (v "e") order
abbrev nextAffine := Expr.pow dLine (add (v "m") (i 1))
abbrev oneLower := Expr.pow q (add (v "p") (i (-1)))
abbrev originalQ := Expr.pow q (v "p")
abbrev stationaryTest : Condition := .eq (v "e") (i 0)
abbrev regularTest : Condition := .ne divisor (i 0)

def weight (weighted : Bool) : Expr := if weighted then affineWeight else i 1
def weightSlope (weighted : Bool) : Expr := if weighted then v "g" else i 0

def wronskian : Expr :=
  add (sub (mul (v "b") (v "d")) (mul (mul (i 2) (v "e")) (v "a")))
    (mul (sub (mul (mul (i 2) (v "c")) (v "d")) (mul (v "b") (v "e"))) (v "x"))

def lowerResidual (weighted : Bool) : Expr :=
  mul (mul (.pow dLine (v "m")) oneLower)
    (add (mul (mul (weightSlope weighted) dLine) q)
      (mul (mul (v "p") (weight weighted)) wronskian))

def lowerResult (weighted : Bool) : Expr :=
  mul (inv divisor) (sub (mul (mul nextAffine (weight weighted)) originalQ) (v "I1"))

def lowerRule (r : CalculusRule) (weighted : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "ByLoweringQuadraticOrder"
    shape := .antiderivRec
    result := lowerResult weighted
    integrals := [("I1", lowerResidual weighted)]
    conditions := [regularTest]
    offCutComplex := []
    description := "Lower the quadratic order without dividing by the discriminant or resultant" }

def stationaryResidual (weighted : Bool) : Expr := if weighted then mul affineWeight originalQ else originalQ

def stationaryRule (r : CalculusRule) (weighted : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "AtStationaryAffine"
    shape := .antiderivRec
    result := mul (.pow (v "d") (v "m")) (v "I1")
    integrals := [("I1", stationaryResidual weighted)]
    conditions := [stationaryTest]
    offCutComplex := []
    description := "Extract the power of the stationary affine factor" }

def writtenBody (weighted : Bool) : Expr := sourceBody q (if weighted then some (v "f", v "g") else none)

private theorem derivative {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (a b c d e f g m p t : 𝕜) {J : 𝕜 → 𝕜}
    (he : e * (m + 2*p + 1) ≠ 0)
    (hD : P.powDefined (d + e*t) m) (hQ : P.powDefined (a + b*t + c*t^2) p)
    (hJ : HasDerivAt J (P.pow (d + e*t) m * P.pow (a + b*t + c*t^2) (p + -1) *
      (g * (d + e*t) * (a + b*t + c*t^2) + p * (f + g*t) *
        (b*d - 2*e*a + (2*c*d - b*e)*t))) t) :
    HasDerivAt (fun u => (e * (m + 2*p + 1))⁻¹ *
      (P.pow (d + e*u) (m + 1) * (f + g*u) * P.pow (a + b*u + c*u^2) p - J u))
      (P.pow (d + e*t) m * (f + g*t) * P.pow (a + b*t + c*t^2) p) t := by
  have hD' := hasDerivAt_pow_add_one K (f := fun u => d + e*u) hD (hasDerivAt_line d e t)
  have hQ' := K.hasDerivAt_comp_div (f := fun u => a + b*u + c*u^2) hQ (hasDerivAt_trinomial a b c t)
  have h := ((((hD'.mul (hasDerivAt_line f g t)).mul hQ').sub hJ).const_mul (e * (m + 2*p + 1))⁻¹)
  refine h.congr_deriv ?_
  simp only [Pi.mul_apply]
  apply (inv_mul_eq_iff_eq_mul₀ he).2
  have hn := K.ne_zero _ _ hQ
  rw [K.pow_add_one m (K.ne_zero _ _ hD), K.pow_add_neg_one p hn]
  have hR : b*d - 2*e*a + (2*c*d - b*e)*t = (d+e*t)*(b+2*c*t)-2*e*(a+b*t+c*t^2) := by ring
  rw [hR]
  generalize a+b*t+c*t^2 = Q at hn ⊢
  generalize P.pow (d+e*t) m = U, P.pow Q p = V
  rw [div_eq_mul_inv]
  field_simp
  ring

/-- The lower-order reduction is valid whenever the single displayed scalar divisor is nonzero. -/
theorem lower_sound {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (weighted : Bool) :
    ReductionHoldsForAllExponents I P "x" [regularTest] (writtenBody weighted)
      (lowerResult weighted) [("I1", lowerResidual weighted)] := by
  intro env hc t ht
  have he := hc _ List.mem_cons_self
  cases weighted <;>
    simp only [writtenBody, sourceBody, weight, weightSlope, lowerResult, lowerResidual, wronskian,
      q, quad, dLine, affineWeight, line, sub, AffineQuadraticReciprocals.sq, inv, i, v, add, mul,
      nextAffine, oneLower, originalQ, divisor, order, regularTest, Bool.false_eq_true, ite_false, ite_true] at ht he ⊢ <;>
    read_powers at ht he ⊢ <;>
    simp only [L.pow.pow_two, L.pow.pow_neg_one, toInt_ofNat, toInt_neg_one, Option.some.injEq,
      exists_eq_left', Int.reduceLT, false_imp_iff, true_or, true_and, neg_one_mul, ← sub_eq_add_neg,
      one_mul, zero_mul, mul_one, zero_add, add_zero, List.mem_singleton] at ht he ⊢
  all_goals
    have h0 := ht.self_of_nhds
    refine ⟨?_, fun J hJ => ⟨?_, ?_⟩⟩
    · intro i hi
      subst i
      read_powers
      simp only [L.pow.pow_two, toInt_ofNat, Option.some.injEq, exists_eq_left', Int.reduceLT,
        false_imp_iff, true_or, true_and]
      exact ht.mono fun _ h => ⟨⟨h.1, L.pow.defined_add_neg_one h.2⟩, trivial⟩
    · exact ht.mono fun _ h => ⟨Or.inl (fun _ => he), L.pow.defined_add_one h.1, h.2⟩
    · have hJ := hJ _ rfl
      read_powers at hJ
      simp only [L.pow.pow_two, neg_one_mul, ← sub_eq_add_neg] at hJ
      rw [sub_eq_add_neg (env "p")] at hJ
      first
      | exact derivative L.pow _ _ _ _ _ _ _ _ _ _ he h0.1 h0.2 hJ
      | simpa using derivative L.pow (env "a") (env "b") (env "c") (env "d") (env "e") 1 0
          (env "m") (env "p") t he h0.1 h0.2 (by simpa using hJ)

/-- The stationary chart needs no condition on the intercept. -/
theorem stationary_sound {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (weighted : Bool) :
    ReductionHoldsForAllExponents I P "x" [stationaryTest] (writtenBody weighted)
      (mul (.pow (v "d") (v "m")) (v "I1")) [("I1", stationaryResidual weighted)] := by
  cases weighted
  · exact L.reduction_holds_pull_constant_affine_power (by intros; rfl) (by intros; rfl) (by decide)
  · exact L.reduction_holds_pull_constant_affine_power_from_product (by intros; rfl) (by intros; rfl) (by decide)

end OSR.Toolkit.AffineQuadraticOrderLowering
