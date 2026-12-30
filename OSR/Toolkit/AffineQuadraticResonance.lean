module

public import OSR.Toolkit.CenteredQuadraticPrimitive
import OSR.FractionalPower.QuadraticToolkit
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # Algebra and derivatives at affine–quadratic resonances

The same normalizations handle a linear numerator at `p = -1`, the
constant quadratic, and cancellation at a simple common root. The original
powers are evaluated before using a rate identity; no product of principal
powers is replaced by a power of a product.
-/

namespace OSR.Toolkit.AffineQuadraticResonance

open OSR.Calculus OSR.FractionalPower

variable {K : Type} [NontriviallyNormedField K] [CharZero K]

abbrev affineValue (d e x : K) := d + e*x
abbrev quadraticValue (a b c x : K) := a + b*x + c*x^2
abbrev quadraticSlope (b c x : K) := b + 2*c*x
abbrev secondFactorValue (b c d e x : K) := b*e + -(c*d) + c*e*x

private theorem affine_deriv (d e t : K) : HasDerivAt (affineValue d e) e t := by
  simpa [affineValue] using ((hasDerivAt_id' t).const_mul e).const_add d

private theorem derivative_of_derivative (b c t : K) : HasDerivAt (quadraticSlope b c) (2*c) t :=
  affine_deriv b (2*c) t

/-- The common-root polynomial is exactly the error in the affine factorization. -/
theorem common_root_factor {a b c d e : K} (hr : c*d^2 - b*d*e + a*e^2 = 0) (t : K) :
    e^2 * quadraticValue a b c t = affineValue d e t * secondFactorValue b c d e t := by
  dsimp [affineValue, quadraticValue, secondFactorValue]
  linear_combination hr

/-- affineValue repeated quadratic and an aligned moving affine factor have the same root. -/
theorem aligned_repeated_root {a b c d e : K} (hc : c ≠ 0)
    (hd : b^2 - 4*a*c = 0) (ha : b*e - 2*c*d = 0) :
    c*d^2 - b*d*e + a*e^2 = 0 := by
  have h : (4*c) * (c*d^2 - b*d*e + a*e^2) = 0 := by
    linear_combination -(e^2)*hd + (b*e-2*c*d)*ha
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hc)

/-- The repeated-root reciprocal has a rational primitive. For a linear
numerator add a logarithm, supplied locally by the real or complex chart. -/
theorem repeated_linear_numerator_at_minus_one {a b c d e t : K} {log : K → K}
    (hc : c ≠ 0) (hd : b^2 - 4*a*c = 0) (ht : quadraticValue a b c t ≠ 0)
    (hlog : HasDerivAt log (quadraticValue a b c t)⁻¹ (quadraticValue a b c t)) :
    HasDerivAt (fun x => (e/(2*c)) * log (quadraticValue a b c x) -
      ((d - e/(2*c)*b)/(2*c)) * (quadraticSlope b c x / quadraticValue a b c x))
      (affineValue d e t / quadraticValue a b c t) t := by
  have dQ : HasDerivAt (quadraticValue a b c) (quadraticSlope b c t) t := hasDerivAt_trinomial a b c t
  have h := ((hlog.comp t dQ).const_mul (e/(2*c))).sub
    (((derivative_of_derivative b c t).div dQ ht).const_mul ((d - e/(2*c)*b)/(2*c)))
  refine h.congr_deriv ?_
  have hD : quadraticSlope b c t ^ 2 = 4*c*quadraticValue a b c t := by
    dsimp [quadraticSlope, quadraticValue]
    linear_combination hd
  have hDQ : (2*c)*quadraticValue a b c t - quadraticSlope b c t * quadraticSlope b c t = -(2*c)*quadraticValue a b c t := by
    rw [← pow_two, hD]
    ring
  change (e/(2*c)) * ((quadraticValue a b c t)⁻¹ * quadraticSlope b c t) -
    ((d - e/(2*c)*b)/(2*c)) * (((2*c)*quadraticValue a b c t - quadraticSlope b c t * quadraticSlope b c t) / (quadraticValue a b c t)^2) = _
  rw [hDQ]
  dsimp [quadraticSlope, affineValue]
  field_simp
  ring

/-- In an aligned chart with `c ≠ 0`, the numerator is the derivative of
`quadraticValue` times the constant `e/(2c)`. -/
theorem aligned_numerator {b c d e : K} (hc : c ≠ 0)
    (ha : b*e - 2*c*d = 0) (x : K) : affineValue d e x = (e/(2*c)) * quadraticSlope b c x := by
  dsimp [affineValue, quadraticSlope]
  field_simp
  linear_combination -ha

/-- affineValue constant quadratic leaves the elementary affine primitive. -/
theorem constant_quadratic_numerator {I : FieldInterpretation K} {P : PowerExtension I}
    (a d e p t : K) : HasDerivAt (fun x => (d*x + (e/2)*x^2) * P.pow a p)
      (affineValue d e t * P.pow a p) t := by
  have h := (((hasDerivAt_id' t).const_mul d).add (((hasDerivAt_id' t).pow 2).const_mul (e/2))).mul_const (P.pow a p)
  refine h.congr_deriv ?_
  simp [affineValue]
  exact Or.inl (by ring)

/-- Opposite orders on proportional bases give zero derivative, without
assigning any global value to the power of the scale ratio. -/
theorem opposite_order_rate {I : FieldInterpretation K} {P : PowerExtension I}
    (law : PowerDerivativeLaws I P) {a b d e m p t : K}
    (hAlign : b*d = e*a) (hOrder : m+p = 0)
    (hA : P.powDefined (affineValue d e t) m) (hB : P.powDefined (affineValue a b t) p) :
    HasDerivAt (fun x => P.pow (affineValue d e x) m * P.pow (affineValue a b x) p) 0 t := by
  have hAt := law.ne_zero _ _ hA
  have hBt := law.ne_zero _ _ hB
  have r : b / affineValue a b t = e / affineValue d e t := by
    apply (div_eq_div_iff hBt hAt).2
    dsimp [affineValue]
    linear_combination hAlign
  have h := (law.hasDerivAt_comp_div (f := affineValue d e) hA (affine_deriv d e t)).mul
    (law.hasDerivAt_comp_div (f := affineValue a b) hB (affine_deriv a b t))
  refine h.congr_deriv ?_
  have hp : p = -m := eq_neg_of_add_eq_zero_right hOrder
  simp only [mul_div_assoc, r]
  rw [hp]
  ring

open OSR.Toolkit.CenteredPowerPrimitive

abbrev secondFactor := add (add (mul b e) (mul (mul (z (-1)) c) d)) (mul (mul c e) x)
abbrev rootReciprocalTests : List Condition := [rootTest, .eq m (z 1), .eq p (z (-1)), .ne e (z 0)]
abbrev proportionalTests : List Condition := [rootTest, .eq (add m p) (z 0), .eq c (z 0), .ne e (z 0)]
abbrev squaredSlope := Expr.pow e (z 2)

/-- At affine order one and quadratic order minus one, cancel the exact
shared factor and leave a single affine reciprocal. -/
theorem cancel_common_root {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (law : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rootReciprocalTests body
      (mul squaredSlope (v "I1")) [("I1", .pow secondFactor (z (-1)))] := by
  refine law.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t ht => ?_
  simp [rootReciprocalTests, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  have hm : env "m" = 1 := hc.2.1
  have hp : env "p" = -1 := hc.2.2.1
  have he : env "e" ≠ 0 := hc.2.2.2
  have hr : env "c"*env "d"^2 - env "b"*env "d"*env "e" + env "a"*env "e"^2 = 0 := by
    linear_combination hc.1
  let U := affineValue (env "d") (env "e") t
  let V := quadraticValue (env "a") (env "b") (env "c") t
  let W := secondFactorValue (env "b") (env "c") (env "d") (env "e") t
  have hQ : P.powDefined V (env "p") := by
    simpa [V, quadraticValue, exprValue, Function.update] using ht.self_of_nhds.2.2.2
  have hv := law.pow.ne_zero _ _ hQ
  have hSplit : env "e"^2 * V = U * W := common_root_factor hr t
  have hw : W ≠ 0 := by
    intro h
    have hz : env "e"^2 * V = 0 := by simpa [h] using hSplit
    exact mul_ne_zero (pow_ne_zero _ he) hv hz
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed, Function.update, neg_mul,
      law.pow.defined_neg_one (u := W) hw, W, secondFactorValue]
    simpa [W, secondFactorValue] using hw
  · simp [TermIsDefined, exprValue, Expr.closed, Function.update]
  · simpa [exprValue, Function.update] using hasDerivAt_const t (env "e"^2)
  · simp only [exprValue, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq,
      not_false_eq_true, Int.cast_ofNat, Int.cast_neg, Int.cast_one, neg_one_mul, hm, hp, neg_mul, one_mul, zpow_ofNat, zpow_neg_one,
      law.pow.pow_one, law.pow.pow_neg_one, law.pow.pow_two]
    change env "e"^2 * W⁻¹ = U * V⁻¹
    simpa only [div_eq_mul_inv] using (div_eq_div_iff hw hv).2 hSplit

/-- If the quadratic drops to degree one, opposite orders give a locally
constant product. Its primitive is `x` times the original product. -/
theorem opposite_orders_at_degree_drop {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (law : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" proportionalTests body (mul x body) := by
  intro env hc t ht
  have hc := law.allConditionsHold_of_conditions hc
  simp [proportionalTests, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  have hc₀ : env "c" = 0 := hc.2.2.1
  have he : env "e" ≠ 0 := hc.2.2.2
  have ha : env "b" * env "d" = env "e" * env "a" := by
    apply mul_left_cancel₀ he
    linear_combination -(hc.1) + env "d"^2 * hc₀
  have ht₀ := (law.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds
  have hA : P.powDefined (affineValue (env "d") (env "e") t) (env "m") := by
    simpa [affineValue, exprValue, Function.update] using ht₀.1.2.2
  have hB : P.powDefined (affineValue (env "a") (env "b") t) (env "p") := by
    simpa [affineValue, exprValue, Function.update, hc₀] using ht₀.2.2.2
  have hd := opposite_order_rate law.pow ha hc.2.1 hA hB
  refine ⟨ht.mono fun _ hv => ⟨trivial, hv⟩, ?_⟩
  simp_rw [(law.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simpa [affineValue, exprValue, Function.update, hc₀] using (hasDerivAt_id' t).fun_mul hd

abbrev linearNumeratorBody := mul affine (.pow quad p)
abbrev constantQuadraticTests : List Condition := [.eq b (z 0), .eq c (z 0)]
abbrev affinePrimitive := add (mul d x) (mul (mul e (.pow (z 2) (z (-1)))) (.pow x (z 2)))
abbrev constantQuadraticPrimitive := mul affinePrimitive (.pow a p)
abbrev discriminant := add (.pow b (z 2)) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev timesTwoC := mul (z 2) c
abbrev quadSlope := add b (mul timesTwoC x)
abbrev logWeight := mul e (.pow timesTwoC (z (-1)))
abbrev rationalNumerator := add d (mul (z (-1)) (mul logWeight b))
abbrev repeatedReciprocalTests : List Condition := [.eq discriminant (z 0), .eq p (z (-1)), .ne c (z 0)]
abbrev repeatedReciprocalPrimitive (logTerm : Expr) := add (mul logWeight logTerm)
  (mul (z (-1)) (mul (mul rationalNumerator (.pow timesTwoC (z (-1)))) (mul quadSlope (.pow quad (z (-1))))))

/-- The degree-zero case for any written affine numerator. -/
theorem constant_quadratic {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (law : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" constantQuadraticTests linearNumeratorBody constantQuadraticPrimitive := by
  intro env hc t ht
  have hc := law.allConditionsHold_of_conditions hc
  simp [constantQuadraticTests, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  refine ⟨ht.mono (fun v hv => ?_), ?_⟩
  · have hv := (law.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    have hd : P.powDefined (env "a") (env "p") := by
      simpa [exprValue, Function.update, hc.1, hc.2] using hv.2.2.2
    apply (law.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    have h2 : P.powDefined (2 : 𝕜) (-1) := law.pow.defined_neg_one (by norm_num)
    simp [TermIsDefined, exprValue, Expr.closed, Function.update, hd, h2]
  · simp_rw [(law.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [affineValue, exprValue, Function.update, hc.1, hc.2, law.pow.pow_neg_one, div_eq_mul_inv] using
      constant_quadratic_numerator (P := P) (env "a") (env "d") (env "e") (env "p") t

/-- The real `p = -1` formula is regular on either sign of a quadratic with a repeated root. -/
theorem repeated_at_minus_one_real :
    AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" repeatedReciprocalTests
      linearNumeratorBody (repeatedReciprocalPrimitive (.app1 .ln (.app1 .abs quad))) := by
  let law := InterpretationLaws.real
  intro env hc t ht
  have hc := law.allConditionsHold_of_conditions hc
  simp [repeatedReciprocalTests, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  have hD : env "b"^2 - 4*env "a"*env "c" = 0 := by linear_combination hc.1
  have hP : env "p" = -1 := hc.2.1
  have hC : env "c" ≠ 0 := hc.2.2
  let q := quadraticValue (env "a") (env "b") (env "c")
  have hdQ u (h : DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" u) linearNumeratorBody) : q u ≠ 0 := by
    have hv := (law.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
    have hv' : PowerExtension.real.powDefined (q u) (env "p") := by
      simpa [q, quadraticValue, exprValue, Function.update] using hv.2.2.2
    exact law.pow.ne_zero _ _ hv'
  refine ⟨ht.mono (fun u hu => ?_), ?_⟩
  · have hn : q u ≠ 0 := hdQ u hu
    have hTwoC : (2 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) hC
    have hInv := law.pow.defined_neg_one hTwoC
    have hInvQ := law.pow.defined_neg_one hn
    apply (law.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [TermIsDefined, exprValue, Expr.closed, Function.update, FieldInterpretation.real,
      hInv, hInvQ, hC, q, quadraticValue] at hn hInvQ ⊢
    exact hn
  · have hq := hdQ t ht.self_of_nhds
    have hl := Real.hasDerivAt_log hq
    have hd := repeated_linear_numerator_at_minus_one (d := env "d") (e := env "e") hC hD hq hl
    simp_rw [(law.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [affineValue, quadraticValue, quadraticSlope, exprValue, Function.update, hP, law.pow.pow_neg_one,
      FieldInterpretation.real, Real.log_abs, div_eq_mul_inv, sub_eq_add_neg] using hd

abbrev logarithmicDerivative := mul quadSlope (.pow quad (z (-1)))
abbrev repeatedRationalPart := mul (z (-1)) (mul (mul rationalNumerator (.pow timesTwoC (z (-1)))) logarithmicDerivative)

/-- The rational part of the resonant primitive does not depend on a log chart. -/
theorem repeated_reciprocal_deriv {a b c t : K} (hd : b^2 - 4*a*c = 0) (ht : quadraticValue a b c t ≠ 0) :
    HasDerivAt (fun u => quadraticSlope b c u / quadraticValue a b c u)
      (-(2*c) / quadraticValue a b c t) t := by
  have hD : quadraticSlope b c t ^ 2 = 4*c*quadraticValue a b c t := by
    dsimp [quadraticSlope, quadraticValue]
    linear_combination hd
  have hQ : HasDerivAt (quadraticValue a b c) (quadraticSlope b c t) t := hasDerivAt_trinomial a b c t
  refine ((derivative_of_derivative b c t).div hQ ht).congr_deriv ?_
  rw [← pow_two, hD]
  field_simp
  ring

/-- At exponent minus one the only residual is the logarithmic derivative
of the quadratic. In particular, neither complex log cut has to be removed
from the source merely to carry out the reduction. -/
theorem repeated_at_minus_one_reduction {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (law : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" repeatedReciprocalTests linearNumeratorBody
      (add repeatedRationalPart (mul logWeight (v "I1"))) [("I1", logarithmicDerivative)] := by
  refine law.reduction_holds_of_given_derivative (by decide) fun env hc t hsrc => ?_
  simp [repeatedReciprocalTests, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] at hc
  have hD : env "b"^2 - 4*env "a"*env "c" = 0 := by linear_combination hc.1
  have hp := hc.2.1
  have hC := hc.2.2
  let q := quadraticValue (env "a") (env "b") (env "c")
  have hpow : P.powDefined (q t) (env "p") := by
    simpa [q, quadraticValue, exprValue, Function.update] using hsrc.2.2.2
  have hq := law.pow.ne_zero _ _ hpow
  let c₂ := 2 * env "c"
  let k := env "e" / c₂
  let l := env "d" - k * env "b"
  have hc₂ : c₂ ≠ 0 := mul_ne_zero (by norm_num) hC
  have hdiv := repeated_reciprocal_deriv hD hq
  have hInv := law.pow.defined_neg_one hc₂
  have hInvQ := law.pow.defined_neg_one hq
  refine ⟨-(l/c₂ * (-c₂/q t)), ?_, law.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _, ⟨?_, ?_, ?_⟩, ?_⟩
  · simpa [c₂, k, l, q, quadraticValue, quadraticSlope, exprValue, Function.update, div_eq_mul_inv,
      sub_eq_add_neg, Pi.neg_def] using (hdiv.const_mul (l/c₂)).neg
  · simp [c₂, q, quadraticValue, TermIsDefined, exprValue, Expr.closed, Function.update, hC, hInv, hInvQ]
    exact hq
  · simp [c₂, TermIsDefined, exprValue, Expr.closed, Function.update, hC, hInv]
  · simp [q, quadraticValue, TermIsDefined, exprValue, Expr.closed, Function.update, hInvQ]
    exact hq
  · simp [c₂, q, k, l, quadraticValue, exprValue, Function.update, hp, law.pow.pow_neg_one,
      sub_eq_add_neg, div_eq_mul_inv] at hq ⊢
    field_simp [hq, hC]
    ring

end OSR.Toolkit.AffineQuadraticResonance
