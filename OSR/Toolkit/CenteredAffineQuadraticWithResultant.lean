module

public import OSR.Toolkit.AffineQuadraticReciprocals
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-! # Aligned affine and quadratic denominators

The centered identity separates the simple affine pole from the quadratic
when their resultant is nonzero. When the poles coincide, differentiating
a rational primitive avoids any choice of square root or logarithm.
-/

namespace OSR.Toolkit.CenteredAffineQuadraticWithResultant

open OSR.Calculus OSR.FractionalPower Filter Topology
open AffineQuadraticReciprocals (v i add mul line)

abbrev z := Expr.int
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev affine := AffineQuadraticReciprocals.line d e
abbrev quad := AffineQuadraticReciprocals.quad b

abbrev aligned : Condition := .eq
  (add (mul (mul (z 2) c) d) (mul (mul (z (-1)) b) e)) (z 0)
abbrev sep := add (mul a (.pow e (z 2))) (mul (mul (z (-1)) c) (.pow d (z 2)))

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- The polynomial identity still holds when some leading or intercept coefficients vanish. -/
theorem centered_identity {a b c d e : K} (h : 2*c*d - b*e = 0) (x : K) :
    e^2 * (a+b*x+c*x^2) = c*(d+e*x)^2 + (a*e^2-c*d^2) := by
  linear_combination -e*x*h

abbrev inverseBody := mul (z 1) (.pow (mul affine quad) (z (-1)))
abbrev inverseTests : List Condition := [aligned, .ne sep (z 0)]
abbrev inverseResult := mul (.pow sep (z (-1)))
  (add (mul (.pow e (z 2)) (v "I1")) (mul (mul (z (-1)) c) (v "I2")))
abbrev inverseIntegrals : List (String × Expr) :=
  [("I1", .pow affine (z (-1))), ("I2", mul affine (.pow quad (z (-1))))]

/-- The repeated rational chart only needs a moving affine factor. The
    centered identity then makes a zero quadratic coefficient impossible
    at a defined source point. -/
abbrev repeatedInverseTests : List Condition := [aligned, .eq sep (z 0), .ne e (z 0)]
abbrev repeatedInversePrimitive := mul
  (mul (mul (z (-1)) e) (.pow (mul (z 2) c) (z (-1))))
  (.pow (.pow affine (z 2)) (z (-1)))

local macro "read_centered" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [inverseBody, inverseTests, inverseResult, inverseIntegrals, repeatedInverseTests,
    repeatedInversePrimitive, aligned, sep, affine, quad, AffineQuadraticReciprocals.quad,
    v, i, z, a, b, c, d, e, add, mul, line, AffineQuadraticReciprocals.sq, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, Function.update, Expr.closed,
    assignmentWithIntegrals, mul_ne_zero_iff] $loc)

/-- Partial fractions with no assumption about either intercept or leading term. -/
theorem aligned_inverse (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" inverseTests inverseBody inverseResult inverseIntegrals := by
  refine L.reductionHolds_of_linear_combination (by decide) ?_
  intro env hc t hF
  read_centered at hc
  obtain ⟨hA, hD⟩ := hc
  read_centered at hF
  obtain ⟨hu, hq⟩ := hF
  have hcenter : 2*env "c"*env "d"-env "b"*env "e" = 0 := by linear_combination hA
  have h := centered_identity (a := env "a") hcenter t
  read_centered at ⊢
  simp [hu, hq, hD]
  generalize hU : env "d" + env "e" * t = U at hu h ⊢
  generalize hQ : env "a" + env "b" * t + env "c" * t ^ 2 = Q at hq h ⊢
  field_simp [hu, hq, hD]
  linear_combination h

/-- At a repeated root the inverse has an elementary rational primitive. -/
theorem repeated_inverse_derivative {a b c d e t : K}
    (hA : 2*c*d - b*e = 0) (hD : a*e^2-c*d^2 = 0)
    (he : e ≠ 0) (hc : c ≠ 0) (hAt : d+e*t ≠ 0) (_hQt : a+b*t+c*t^2 ≠ 0) :
    HasDerivAt (fun x => (-e/(2*c)) * ((d+e*x)^2)⁻¹)
      ((d+e*t)*(a+b*t+c*t^2))⁻¹ t := by
  have dA : HasDerivAt (fun x : K => d+e*x) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  refine (((dA.pow 2).fun_inv (pow_ne_zero 2 hAt)).const_mul (-e/(2*c))).congr_deriv ?_
  have h := centered_identity (a := a) hA t
  rw [hD, add_zero] at h
  have hQ : a+b*t+c*t^2 = c*(d+e*t)^2/e^2 := by
    apply (eq_div_iff (pow_ne_zero 2 he)).2
    simpa [mul_comm] using h
  rw [hQ]
  simp only [Pi.pow_apply]
  field_simp [hAt, hc, he]
  ring

theorem repeated_inverse_holds (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" repeatedInverseTests inverseBody repeatedInversePrimitive := by
  intro env h t ht
  have h := L.allConditionsHold_of_conditions h
  read_centered at h
  obtain ⟨hAlign, hsep, he⟩ := h
  let A (w : K) := env "d"+env "e"*w
  let Q (w : K) := env "a"+env "b"*w+env "c"*w^2
  have hcenter : 2*env "c"*env "d"-env "b"*env "e" = 0 := by linear_combination hAlign
  have hD : env "a"*env "e"^2-env "c"*env "d"^2 = 0 := by linear_combination hsep
  have reads (w : K) (hw : DefinedWithPowers I P (Function.update env "x" w) inverseBody) :
      A w ≠ 0 ∧ Q w ≠ 0 := by
    have hw := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hw
    simpa [inverseBody, affine, quad, AffineQuadraticReciprocals.quad, v, i, z, b, d, e, add, mul, line, AffineQuadraticReciprocals.sq, TermIsDefined, exprValue, Function.update, A, Q,
      mul_ne_zero_iff] using hw
  obtain ⟨ha, hq⟩ := reads t ht.self_of_nhds
  have hc : env "c" ≠ 0 := by
    intro hc
    have hi := centered_identity (a := env "a") hcenter t
    change env "e"^2 * Q t = env "c" * A t^2 + _ at hi
    rw [hD, hc, zero_mul, zero_add] at hi
    exact (mul_ne_zero (pow_ne_zero 2 he) hq) hi
  refine ⟨ht.mono fun w hw => ?_, ?_⟩
  · obtain ⟨haw, _⟩ := reads w hw
    apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2
    simp [repeatedInversePrimitive, affine, v, z, d, e, c, mul, line, TermIsDefined, exprValue, Function.update, A, hc, haw]
  · have hd := repeated_inverse_derivative hcenter hD he hc ha hq
    simp_rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simpa [repeatedInversePrimitive, inverseBody, affine, quad, AffineQuadraticReciprocals.quad, v, i, z, b, c, d, e, add, mul, line, AffineQuadraticReciprocals.sq, exprValue, Function.update, A, Q,
      div_eq_mul_inv, neg_mul] using hd

end OSR.Toolkit.CenteredAffineQuadraticWithResultant
