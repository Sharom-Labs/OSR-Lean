module

public import OSR.Toolkit.HomogeneousQuadraticReduction
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.VariantCoverage

@[expose] public section

/-! # Degree charts for the first quadratic binomial

These written rules require `p < -1`, but admit a zero quadratic
coefficient. In that case the binomial power is constant.
At zero intercept, the homogeneous recurrence needs `1 + 2p ≠ 0`.
With both coefficients nonzero, the ordinary recurrence instead needs
`p + 1 ≠ 0`. Both follow from the same written exponent test.
-/

namespace OSR.Toolkit.WrittenQuadraticBinomialCoverage

open OSR OSR.Calculus OSR.FractionalPower HomogeneousQuadraticReduction Filter Topology

abbrev zeroSlope := Condition.eq c (.int 0)
abbrev zeroIntercept := Condition.eq a (.int 0)
abbrev nonzeroSlope := Condition.ne c (.int 0)
abbrev nonzeroIntercept := Condition.ne a (.int 0)
abbrev nonresonant := Condition.ne denominator (.int 0)
abbrev belowPole := Condition.gt (.int (-1)) p
abbrev poleGuard := Condition.ne (.app2 .add p (.int 1)) (.int 0)
abbrev poleGuardDirect := Condition.ne p (.int (-1))
abbrev constantFactor := Expr.pow a p
abbrev constantResidual := Expr.pow secondBase q
abbrev constantResult := Expr.app2 .mul constantFactor (.var "I1")

/-- At zero slope, the first power is constant without any branch factoring. -/
def stationary (r : CalculusRule) : CalculusRule :=
  { r with
    id := r.id ++ "AtConstantBinomial"
    conditions := [zeroSlope]
    result := constantResult
    integrals := [("I1", constantResidual)] }

theorem stationary_holds {K : Type} [NontriviallyNormedField K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" [zeroSlope] body constantResult [("I1", constantResidual)] := by
  refine L.reductionHolds_of_linear_combination rfl fun env hc t ht => ?_
  have hz : env "c" = 0 := by
    simpa [zeroSlope, c, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  refine ⟨⟨ht.2, trivial⟩, ?_, ?_⟩
  · simpa [body, firstBase, constantFactor, a, c, p, x, TermIsDefined, Expr.closed,
      exprValue, assignmentWithIntegrals, Function.update, hz] using ht.1
  · simp [body, firstBase, constantResult, constantFactor, a, c, p, exprValue,
      assignmentWithIntegrals, Function.update, hz]

/-- The literal selectors imply nonresonance; the variants need not retain
that strict order inequality. This applies at every written source point,
not only the sample used to establish nonemptiness. -/
theorem coversAt {K : Type} [NontriviallyNormedField K] (S : CoverageReading K)
    {r ordinary homogeneous constant : CalculusRule}
    (hbelow : belowPole ∈ r.conditions)
    (readBelow : ∀ env, S.condition env belowPole → env "p" + 1 ≠ 0 ∧ 1 + 2 * env "p" ≠ 0)
    (readEq : ∀ env j, S.condition env (.eq (.var j) (.int 0)) ↔ env j = 0)
    (readNe : ∀ env j, S.condition env (.ne (.var j) (.int 0)) ↔ env j ≠ 0)
    (readPole : ∀ env, (env "p" + 1 ≠ 0) → S.condition env poleGuard ∧ S.condition env poleGuardDirect)
    (readResonance : ∀ env, 1 + 2 * env "p" ≠ 0 → S.condition env nonresonant)
    (hOrd : ∀ z ∈ ordinary.conditions, z = nonzeroSlope ∨ z = nonzeroIntercept ∨ z = poleGuard ∨
      z = poleGuardDirect ∨ z ∈ r.conditions)
    (hHom : homogeneous.conditions = HomogeneousQuadraticReduction.conditions)
    (hConst : constant.conditions = [zeroSlope])
    (readBody : ∀ env t, S.SourceAt r env t → ∀ v ∈ [ordinary, homogeneous, constant],
      ∀ᶠ x in 𝓝 t, S.defined v (Function.update env v.x x)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf v.body (S.cuts v)) v.excluded)) :
    S.CoversAt r [ordinary, homogeneous, constant] := by
  intro env t h
  have ⟨hp, hh⟩ := readBelow env (h.1 belowPole hbelow)
  by_cases hc : env "c" = 0
  · refine ⟨constant, by simp, ?_, readBody env t h _ (by simp)⟩
    intro test ht
    have he : test = zeroSlope := List.mem_singleton.1 (hConst ▸ ht)
    subst test
    exact (readEq env "c").2 hc
  by_cases ha : env "a" = 0
  · refine ⟨homogeneous, by simp, ?_, readBody env t h _ (by simp)⟩
    intro test ht
    rw [hHom] at ht
    simp only [HomogeneousQuadraticReduction.conditions, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact (readEq env "a").2 ha
    · exact readResonance env hh
  · refine ⟨ordinary, by simp, ?_, readBody env t h _ (by simp)⟩
    intro z hz
    rcases hOrd z hz with rfl | rfl | rfl | rfl | hr
    · exact (readNe env "c").2 hc
    · exact (readNe env "a").2 ha
    · exact (readPole env hp).1
    · exact (readPole env hp).2
    · exact h.1 z hr

private theorem implications_real (p : ℝ) (h : p < -1) : p + 1 ≠ 0 ∧ 1 + 2 * p ≠ 0 :=
  ⟨by linarith, by linarith⟩

private theorem implications_complex (p : ℂ) (h : p.re < -1) : p + 1 ≠ 0 ∧ 1 + 2 * p ≠ 0 := by
  have H := implications_real p.re h
  constructor
  · intro hz
    exact H.1 (by simpa using congrArg Complex.re hz)
  · intro hz
    exact H.2 (by simpa [Complex.mul_re] using congrArg Complex.re hz)

/-- The real condition reader for the intercept charts. -/
theorem coversAt_real (E : HeadInterpretation ℝ) {r ordinary homogeneous constant : CalculusRule}
    (hbelow : belowPole ∈ r.conditions)
    (hOrd : ∀ z ∈ ordinary.conditions, z = nonzeroSlope ∨ z = nonzeroIntercept ∨ z = poleGuard ∨
      z = poleGuardDirect ∨ z ∈ r.conditions)
    (hHom : homogeneous.conditions = HomogeneousQuadraticReduction.conditions)
    (hConst : constant.conditions = [zeroSlope])
    (readBody : ∀ env t, (CoverageReading.real E).SourceAt r env t → ∀ v ∈ [ordinary, homogeneous, constant],
      ∀ᶠ x in 𝓝 t, (CoverageReading.real E).defined v (Function.update env v.x x)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf v.body ((CoverageReading.real E).cuts v)) v.excluded)) :
    (CoverageReading.real E).CoversAt r [ordinary, homogeneous, constant] := by
  refine coversAt _ hbelow (fun env h => implications_real _ ?_) ?_ ?_ ?_ ?_ hOrd hHom hConst readBody
  all_goals simp_all [CoverageReading.real, belowPole, poleGuard, poleGuardDirect, nonresonant,
    p, denominator, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, sub_ne_zero, sub_eq_add_neg]
  intro env hp hz
  exact hp (by rw [hz]; simp)

/-- The principal-value condition reader for the same intercept charts. -/
theorem coversAt_complex (E : HeadInterpretation ℂ) {r ordinary homogeneous constant : CalculusRule}
    (hbelow : belowPole ∈ r.conditions)
    (hOrd : ∀ z ∈ ordinary.conditions, z = nonzeroSlope ∨ z = nonzeroIntercept ∨ z = poleGuard ∨
      z = poleGuardDirect ∨ z ∈ r.conditions)
    (hHom : homogeneous.conditions = HomogeneousQuadraticReduction.conditions)
    (hConst : constant.conditions = [zeroSlope])
    (readBody : ∀ env t, (CoverageReading.complex E).SourceAt r env t → ∀ v ∈ [ordinary, homogeneous, constant],
      ∀ᶠ x in 𝓝 t, (CoverageReading.complex E).defined v (Function.update env v.x x)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf v.body ((CoverageReading.complex E).cuts v)) v.excluded)) :
    (CoverageReading.complex E).CoversAt r [ordinary, homogeneous, constant] := by
  refine coversAt _ hbelow (fun env h => implications_complex _ ?_) ?_ ?_ ?_ ?_ hOrd hHom hConst readBody
  all_goals simp_all [CoverageReading.complex, belowPole, poleGuard, poleGuardDirect, nonresonant,
    p, denominator, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, sub_ne_zero, sub_eq_add_neg]
  intro env hp hz
  exact hp (by rw [hz]; simp)

end OSR.Toolkit.WrittenQuadraticBinomialCoverage
