module

public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules068To093WithSqrtOfLinearOrQuadratic
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # The quotient-of-roots substitution without resultant normalization

The quartic in the substituted variable is the quadratic pulled back
by the affine ratio with its denominator cleared. Keep the entire
quartic, rather than dividing by its constant coefficient. Its sign
on the substitution image is fixed by the source, even when that
coefficient is zero or negative.
-/

namespace OSR.Toolkit.UnnormalizedRootQuotient

open OSR.Calculus OSR.FractionalPower Filter Topology

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev root (secondAffineExpr : Expr) := Expr.app2 .root secondAffineExpr (z 2)
abbrev inv (secondAffineExpr : Expr) := Expr.pow secondAffineExpr (z (-1))
abbrev squareExpr (secondAffineExpr : Expr) := Expr.pow secondAffineExpr (z 2)
abbrev neg (secondAffineExpr : Expr) := mul (z (-1)) secondAffineExpr
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev f := v "f"
abbrev g := v "g"
abbrev firstAffineExpr := add d (mul e x)
abbrev secondAffineExpr := add f (mul g x)
abbrev quadraticExpr (full : Bool) := add (if full then add a (mul b x) else a) (mul c (squareExpr x))
abbrev δ := add (mul e f) (mul (mul (z (-1)) d) g)
abbrev firstResultant (full : Bool) := add (if full then add (mul c (squareExpr f)) (neg (mul (mul b f) g)) else mul c (squareExpr f)) (mul a (squareExpr g))
abbrev secondJacobian (full : Bool) := add (if full then add (mul c (squareExpr d)) (neg (mul (mul b d) e)) else mul c (squareExpr d)) (mul a (squareExpr e))
abbrev secondResultant (full : Bool) := add (if full then add (add (mul (mul (mul (z 2) c) d) f)
  (neg (mul (mul b e) f))) (neg (mul (mul b d) g)) else mul (mul (mul (z 2) c) d) f) (mul (mul (mul (z 2) a) e) g)
abbrev quartic (full : Bool) := add (add (firstResultant full) (mul (neg (secondResultant full)) (squareExpr x))) (mul (secondJacobian full) (.pow x (z 4)))
abbrev source (full : Bool) := mul (z 1) (inv (mul (mul (root firstAffineExpr) (root secondAffineExpr)) (root (quadraticExpr full))))
abbrev rootQuotientResidual (full : Bool) := mul (z 1) (inv (root (quartic full)))
abbrev coordinate := mul (root secondAffineExpr) (inv (root firstAffineExpr))
abbrev factor := mul (mul (z (-2)) (root (squareExpr δ))) (inv δ)
abbrev tests := [Condition.ne δ (z 0)]

/-- Binary quadratic transformation, evaluated at the ratio of the two affine forms. -/
theorem pullback (a b c d e f g t : ℝ) (h : d+e*t ≠ 0) :
    c*f^2-b*f*g+a*g^2 - (2*c*d*f-b*e*f-b*d*g+2*a*e*g)*((f+g*t)*(d+e*t)⁻¹) +
        (c*d^2-b*d*e+a*e^2)*((f+g*t)*(d+e*t)⁻¹)^2 =
      (e*f-d*g)^2*(a+b*t+c*t^2)*((d+e*t)^2)⁻¹ := by
  field_simp; ring

/-- The unnormalized radicand is positive at every defined real source point. -/
theorem positive_pullback {D U V : ℝ} (hD : D ≠ 0) (hU : 0 < U) (hV : 0 < V) :
    0 < D^2*V*(U^2)⁻¹ ∧ Real.sqrt (D^2*V*(U^2)⁻¹) = Real.sqrt (D^2)*Real.sqrt V*U⁻¹ := by
  refine ⟨by positivity, ?_⟩
  rw [Real.sqrt_mul (mul_nonneg (sq_nonneg D) hV.le), Real.sqrt_mul (sq_nonneg D), Real.sqrt_inv, Real.sqrt_sq hU.le]

theorem chart (E : HeadInterpretation ℝ) (full : Bool) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" tests (source full) (mul factor (v "I1"))
      [("I1", rootQuotientResidual full)] [("I1", coordinate)] := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t ht => ?_
  let b₀ := if full then env "b" else 0
  let A₀ (u : ℝ) := env "d" + env "e"*u
  let B₀ (u : ℝ) := env "f" + env "g"*u
  let Q₀ (u : ℝ) := env "a" + b₀*u + env "c"*u^2
  let D := env "e"*env "f" - env "d"*env "g"
  let root₂ (u : ℝ) := (FieldInterpretation.real.withHeadInterpretation E).root u 2
  have hD : D ≠ 0 := by
    simp only [tests, δ, v, e, f, d, g, add, mul, z] at hc
    read_rule at hc
    simpa [D, sub_eq_add_neg] using hc
  have hs : ∀ᶠ u in 𝓝 t, 0 < A₀ u ∧ 0 < B₀ u ∧ 0 < Q₀ u := by
    filter_upwards [ht] with u h
    have hh : 0 ≤ A₀ u ∧ 0 ≤ B₀ u ∧ 0 ≤ Q₀ u ∧ root₂ (A₀ u) * root₂ (B₀ u) * root₂ (Q₀ u) ≠ 0 := by
      cases full <;> simp only [source, root, inv, mul, add, squareExpr, firstAffineExpr, secondAffineExpr, quadraticExpr, x, a, b, c, d, e, f, g, v, z] at h <;>
        read_rule at h <;> simpa [A₀, B₀, Q₀, b₀, root₂, FieldInterpretation.withHeadInterpretation, real_root_defined_two, and_assoc] using h
    refine ⟨?_, ?_, ?_⟩
    · exact pos_of_real_sqrt_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hh.2.2.2))
    · exact pos_of_real_sqrt_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hh.2.2.2))
    · exact pos_of_real_sqrt_ne_zero (right_ne_zero_of_mul hh.2.2.2)
  have hAD : ∀ᶠ u in 𝓝 t, HasStrictDerivAt A₀ (env "e") u ∧
      (FieldInterpretation.real.withHeadInterpretation E).rootDefined (A₀ u) 2 ∧ A₀ u ≠ 0 := hs.mono fun u hu =>
    ⟨(((hasStrictDerivAt_id u).const_mul (env "e")).const_add (env "d")).congr_deriv (by simp),
      (L.root_of_pos _ hu.1).1, hu.1.ne'⟩
  have hBD : ∀ᶠ u in 𝓝 t, HasStrictDerivAt B₀ (env "g") u ∧
      (FieldInterpretation.real.withHeadInterpretation E).rootDefined (B₀ u) 2 ∧ B₀ u ≠ 0 := hs.mono fun u hu =>
    ⟨(((hasStrictDerivAt_id u).const_mul (env "g")).const_add (env "f")).congr_deriv (by simp),
      (L.root_of_pos _ hu.2.1).1, hu.2.1.ne'⟩
  let C := -2*root₂ (D^2)*D⁻¹
  let y (u : ℝ) := root₂ (B₀ u) * (root₂ (A₀ u))⁻¹
  let rate (u : ℝ) := -D * (2*A₀ u*root₂ (A₀ u)*root₂ (B₀ u))⁻¹
  refine ⟨C, rate, ?_⟩
  filter_upwards [hs, L.eventually_hasStrictDerivAt_root_comp hAD,
    L.eventually_hasStrictDerivAt_root_comp hBD] with u hu hA hB
  have hy := hasStrictDerivAt_root_div_root (rN := fun w => root₂ (B₀ w)) (rD := fun w => root₂ (A₀ w)) hB hA
  have hd : env "g"*A₀ u - B₀ u*env "e" = -D := by simp only [A₀, B₀, D]; ring
  rw [hd] at hy
  have hrate : rate u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hD)
    (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hu.1.ne') hA.1) hB.1))
  have hy₂ : y u ^ 2 = B₀ u * (A₀ u)⁻¹ := by
    dsimp only [y]
    rw [mul_pow, inv_pow]
    congr 1
    · exact hB.2.1
    · rw [show root₂ (A₀ u)^2 = A₀ u from hA.2.1]
  have hy₄ : y u ^ 4 = (B₀ u * (A₀ u)⁻¹)^2 := by rw [← hy₂]; ring
  have hW := pullback (env "a") b₀ (env "c") (env "d") (env "e") (env "f") (env "g") u hu.1.ne'
  have hp := positive_pullback hD hu.1 hu.2.2
  have hprod : C * ((root₂ (D^2*Q₀ u*((A₀ u)^2)⁻¹))⁻¹ * rate u) =
      (root₂ (A₀ u)*root₂ (B₀ u)*root₂ (Q₀ u))⁻¹ := by
    change -2 * Real.sqrt (D^2) * D⁻¹ * ((Real.sqrt (D^2*Q₀ u*((A₀ u)^2)⁻¹))⁻¹ * rate u) = _
    rw [hp.2]
    dsimp only [rate]
    change _ = (root₂ (A₀ u)*root₂ (B₀ u)*Real.sqrt (Q₀ u))⁻¹
    field_simp [hD, hA.1, hB.1, hu.1.ne', (Real.sqrt_pos.2 hu.2.2).ne', (Real.sqrt_pos.2 (sq_pos_of_ne_zero hD)).ne']
  have hCoord : y u = (FieldInterpretation.real.withHeadInterpretation E).root (env "f" + env "g" * u) 2 *
      ((FieldInterpretation.real.withHeadInterpretation E).root (env "d" + env "e" * u) 2)⁻¹ := rfl
  have hDelta : env "e" * env "f" + -1 * env "d" * env "g" = D := by dsimp [D]; ring
  have hQuartic :
      ((if full then env "c" * env "f" ^ 2 + -1 * (env "b" * env "f" * env "g") else env "c" * env "f" ^ 2) +
        env "a" * env "g" ^ 2) +
        -1 * ((if full then 2 * env "c" * env "d" * env "f" + -1 * (env "b" * env "e" * env "f") +
          -1 * (env "b" * env "d" * env "g") else 2 * env "c" * env "d" * env "f") +
          2 * env "a" * env "e" * env "g") * y u ^ 2 +
        ((if full then env "c" * env "d" ^ 2 + -1 * (env "b" * env "d" * env "e") else env "c" * env "d" ^ 2) +
          env "a" * env "e" ^ 2) * y u ^ 4 = D ^ 2 * Q₀ u * ((A₀ u)^2)⁻¹ := by
    rw [hy₂, hy₄]
    cases full <;> dsimp [D, A₀, B₀, Q₀, b₀] at hW ⊢ <;>
      convert hW using 1 <;> ring
  -- Read the same real substitution in both polynomial source shapes.
  cases full <;> simp only [source, rootQuotientResidual, quartic, firstResultant, secondResultant, secondJacobian, coordinate, factor, root, inv, squareExpr, neg,
    mul, add, firstAffineExpr, secondAffineExpr, quadraticExpr, δ, x, a, b, c, d, e, f, g, v, z, Bool.false_eq_true, ite_false, ite_true,
    mul_one] <;> read_rule
  all_goals
    simp only [Bool.false_eq_true, ite_false, ite_true] at hQuartic
    rw [← hCoord, hQuartic, hDelta]
    refine ⟨⟨?_, hy, hrate⟩, ⟨?_, rfl⟩, ?_, ?_⟩
    · exact ⟨(L.root_of_pos _ hu.2.1).1, (L.root_of_pos _ hu.1).1, hA.1⟩
    · exact ⟨(L.root_of_pos _ (sq_pos_of_ne_zero hD)).1, hD⟩
    · exact ⟨(L.root_of_pos _ hp.1).1, (Real.sqrt_pos.2 hp.1).ne'⟩
    · simpa [one_mul, Q₀, b₀, A₀, B₀, root₂] using hprod.symm

end OSR.Toolkit.UnnormalizedRootQuotient

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.UnnormalizedRootQuotient

/-- Keep the original formulas with exactly the written selectors. -/
def rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution with
    id := rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:82"
    conditions := [.ne δ (z 0), .ne (add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)) (z 0), .ne (secondJacobian true) (z 0)] }

/-- Keep the unnormalized quartic in the residual. -/
def rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution with
    id := rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution.id ++ "WithoutResultantNormalization"
    conditions := tests
    result := mul factor (v "I1")
    integrals := [("I1", rootQuotientResidual true)] }

noncomputable def rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization.heads : List HeadSemantics := []

theorem rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization.heads rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization.heads], fun E _ => chart E true⟩

/-- Keep the original formulas with exactly the written selectors. -/
def rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution with
    id := rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:83"
    conditions := [.ne δ (z 0), .ne (secondJacobian false) (z 0)] }

/-- Keep the unnormalized quartic in the residual. -/
def rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization : CalculusRule :=
  { rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution with
    id := rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution.id ++ "WithoutResultantNormalization"
    conditions := tests
    result := mul factor (v "I1")
    integrals := [("I1", rootQuotientResidual false)] }

noncomputable def rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization.heads : List HeadSemantics := []

theorem rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization.heads rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization.heads], fun E _ => chart E false⟩

end OSR.Rubi

/-! # Exact real witnesses and coverage for the quotient of roots

The negative constant coefficient in the witness does not come from
an undefined source square root. The three source radicands at `1`
are all `1`. The residual radicand becomes negative only because the
printed formula divides the transformed polynomial by `-1`.

The coverage argument uses the determinant test already present in
both originals. It adds neither a cut nor a zero exclusion, and
keeps the exact order of both source factors.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.UnnormalizedRootQuotient

private def witness (s : String) : ℝ :=
  if s = "a" then -1 else if s = "c" then 2 else if s = "b" ∨ s = "e" ∨ s = "f" then 0 else 1

private theorem source_near_one : ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ 0 < -1+2*t^2 := by
  have h : ContinuousAt (fun t : ℝ => -1+2*t^2) 1 := by fun_prop
  exact (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)).and (h.eventually (lt_mem_nhds (by norm_num)))

local macro "read_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, intValue?_eq_some_iff, substitutedValueAtWithPowers, List.lookup, List.head!,
    v, z, add, mul, root, inv, squareExpr, neg, δ, secondJacobian, tests, a, b, c, d, e, f, g, real_root_two])

/-- Normalizing by the second resultant makes the written residual undefined. -/
noncomputable def rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- Normalization by the second resultant makes the residual undefined at a regular real source point. -/
theorem rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted.heads rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted .real := by
  intro h
  have hE : (HeadInterpretation.none : HeadInterpretation ℝ).Admits HeadSemantics.real [] := by
    simp [HeadInterpretation.Admits]
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted) rfl witness 1
    ?_ ?_ ("I1", (rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution).integrals.head!.2) ?_ ?_ (h.2 .none hE)
  · read_witness [rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, witness]
  · filter_upwards [source_near_one] with t ⟨ht, hq⟩
    read_witness [rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, witness, ht.le, ht.ne', hq.le, hq.ne', (Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 hq).ne']
  · exact List.mem_cons_self
  · read_witness [rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, witness]

/-- Keeping the entire quartic covers the original written source range. -/
theorem rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted [] [rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_witness [rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, witness]
  · filter_upwards [source_near_one] with t ⟨ht, hq⟩
    read_witness [rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitution, witness, ht.le, ht.ne', hq.le, hq.ne', (Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 hq).ne']
  · intro E _ env t ht
    refine ⟨rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization, by simp, ?_, ht.2⟩
    intro cond h
    have he : cond = .ne δ (z 0) := by simpa only [rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionWithoutResultantNormalization, tests, List.mem_cons, List.not_mem_nil, or_false] using h
    rw [he]
    exact ht.1 _ (by simp [rubi01_02_01_04Version4_16Rule082OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticSubstitutionAsPrinted])

/-- Normalizing by the second resultant makes the written residual undefined. -/
noncomputable def rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- Normalization by the second resultant makes the residual undefined at a regular real source point. -/
theorem rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted .real := by
  intro h
  have hE : (HeadInterpretation.none : HeadInterpretation ℝ).Admits HeadSemantics.real [] := by
    simp [HeadInterpretation.Admits]
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted) rfl witness 1
    ?_ ?_ ("I1", (rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution).integrals.head!.2) ?_ ?_ (h.2 .none hE)
  · read_witness [rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, witness]
  · filter_upwards [source_near_one] with t ⟨ht, hq⟩
    read_witness [rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, witness, ht.le, ht.ne', hq.le, hq.ne', (Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 hq).ne']
  · exact List.mem_cons_self
  · read_witness [rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, witness]

/-- Keeping the entire quartic covers the original written source range. -/
theorem rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted [] [rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_witness [rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, witness]
  · filter_upwards [source_near_one] with t ⟨ht, hq⟩
    read_witness [rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, witness, ht.le, ht.ne', hq.le, hq.ne', (Real.sqrt_pos.2 ht).ne', (Real.sqrt_pos.2 hq).ne']
  · intro E _ env t ht
    refine ⟨rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization, by simp, ?_, ht.2⟩
    intro cond h
    have he : cond = .ne δ (z 0) := by simpa only [rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithoutResultantNormalization, tests, List.mem_cons, List.not_mem_nil, or_false] using h
    rw [he]
    exact ht.1 _ (by simp [rubi01_02_01_04Version4_16Rule083OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted])

end OSR.Rubi
