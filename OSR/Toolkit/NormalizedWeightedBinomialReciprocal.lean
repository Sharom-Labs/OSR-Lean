module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.VariantCoverage

@[expose] public section

/-! # Normalize a weighted binomial reciprocal without introducing roots

Extract the intercept when it is nonzero, leaving a binomial with unit
constant coefficient. If the intercept vanishes, extract the leading
coefficient and leave a monomial reciprocal. No square-root factorization
is needed. In particular the first chart works for same-sign coefficients
where the factors of the printed real partial fractions do not exist.

The expression `Y` is used exactly as in the source, not replaced by a
power at a different exponent. This is important for symbolic orders.
-/

namespace OSR.Toolkit.NormalizedWeightedBinomialReciprocal

open OSR.Calculus OSR.FractionalPower Filter Topology

abbrev a := Expr.var "a"
abbrev c := Expr.var "c"
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev div := Expr.app2 .div
abbrev inv (e : Expr) := Expr.pow e (z (-1))
abbrev denom (Y : Expr) := add a (mul c Y)
abbrev source (W Y : Expr) := mul W (inv (denom Y))
abbrev condition (hasIntercept : Bool) : List Condition :=
  if hasIntercept then [.ne a (z 0)] else [.eq a (z 0), .ne c (z 0)]
abbrev result (hasIntercept : Bool) :=
  mul (inv (if hasIntercept then a else c)) (.var "I1")
abbrev kernel (Y : Expr) (hasIntercept : Bool) :=
  if hasIntercept then add (z 1) (mul (div c a) Y) else Y
abbrev integrals (W Y : Expr) (hasIntercept : Bool) : List (String × Expr) :=
  [("I1", mul W (inv (kernel Y hasIntercept)))]

/-- Definedness of a literal reciprocal is equivalent to definedness and
nonvanishing of its argument, also when the argument is itself a power. -/
private theorem defined_inv {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    {ρ : String → K} {e : Expr} :
    DefinedWithPowers I P ρ (inv e) ↔ DefinedWithPowers I P ρ e ∧ evalWithPowers I P ρ e ≠ 0 := by
  constructor
  · rintro ⟨he, _, h⟩
    refine ⟨he, ?_⟩
    rcases h with ⟨_, n, hn, h⟩ | h
    · have hn' : (-1 : K) = n := by simpa [evalWithPowers] using (I.toInt?_eq _ _).mp hn
      have : n = -1 := by exact_mod_cast hn'.symm
      subst n
      exact h (by decide)
    · exact L.pow.ne_zero _ _ h
  · rintro ⟨he, hn⟩
    refine ⟨he, trivial, .inl ⟨rfl, -1, ?_, fun _ => hn⟩⟩
    apply (I.toInt?_eq _ _).2
    simp [evalWithPowers]

/-- Both charts are exact for any defined weight and written binomial power. -/
theorem lower {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    (W Y : Expr) (hasIntercept : Bool) :
    ReductionHoldsForAllExponents I P "x" (condition hasIntercept) (source W Y)
      (result hasIntercept) (integrals W Y hasIntercept) := by
  have linear : ∀ j, isLinearInIntegrals "x" ((integrals W Y j).map (·.1)) (result j) = true := by
    intro j
    cases j <;> simp [isLinearInIntegrals, result, integrals, mul, inv, a, c, z, Expr.variesWith, Expr.varList, Expr.closed, isConstantCoefficient]
  refine reductionHoldsForAllExponents_of_linear (linear hasIntercept) fun env hc t hF => ?_
  let ρ := Function.update env "x" t
  obtain ⟨hW, hD, hQ⟩ := And.imp_right (defined_inv L).mp hF
  have hY : DefinedWithPowers I P ρ Y := hD.2.2
  let y := evalWithPowers I P ρ Y
  simp only [denom, add, mul, a, c, evalWithPowers, ρ, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "c" ≠ "x")] at hQ
  have finish (j : Bool) (hc' : env (if j then "a" else "c") ≠ 0)
      (hK : DefinedWithPowers I P ρ (inv (kernel Y j)))
      (hEq : env (if j then "a" else "c") * evalWithPowers I P ρ (kernel Y j) =
        env "a" + env "c" * y) :
      (∀ i ∈ integrals W Y j, DefinedWithPowers I P ρ i.2) ∧
        ∀ w, (∀ i ∈ integrals W Y j, w i.1 = evalWithPowers I P ρ i.2) →
          DefinedWithPowers I P (assignmentWithConstantIntegralValues env ["I1"] w) (result j) ∧
          evalWithPowers I P (assignmentWithConstantIntegralValues env ["I1"] w) (result j) =
            evalWithPowers I P ρ (source W Y) := by
    refine ⟨?_, fun w hw => ?_⟩
    · intro i hi
      rw [List.mem_singleton] at hi
      subst i
      exact ⟨hW, hK⟩
    · have hw' := hw ("I1", mul W (inv (kernel Y j))) List.mem_cons_self
      have aux {d k : K} (h : d*k = env "a" + env "c" * y) :
          d⁻¹ * (evalWithPowers I P ρ W * k⁻¹) = evalWithPowers I P ρ W * (env "a" + env "c" * y)⁻¹ := by
        rw [← h, mul_inv_rev]
        ring
      cases j
      · refine ⟨⟨(defined_inv L).2 ⟨trivial, hc'⟩, trivial⟩, ?_⟩
        have hw'' : w "I1" = evalWithPowers I P ρ W * (evalWithPowers I P ρ Y)⁻¹ := by
          simpa [evalWithPowers, L.pow.pow_neg_one, kernel] using hw'
        simpa [result, source, denom, kernel, evalWithPowers, assignmentWithConstantIntegralValues,
          L.pow.pow_neg_one, ρ, y, Function.update, hw''] using aux hEq
      · refine ⟨⟨(defined_inv L).2 ⟨trivial, hc'⟩, trivial⟩, ?_⟩
        have hw'' : w "I1" = evalWithPowers I P ρ W *
            (1 + env "c" / env "a" * y)⁻¹ := by
          simpa [evalWithPowers, L.pow.pow_neg_one, kernel, ρ, y, Function.update] using hw'
        simpa [result, source, denom, kernel, evalWithPowers, assignmentWithConstantIntegralValues,
          L.pow.pow_neg_one, ρ, y, Function.update, hw''] using aux hEq
  cases hasIntercept
  · have ha : env "a" = 0 := by simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    have hc' : env "c" ≠ 0 := by simpa [evalWithPowers] using (hc _ (List.mem_cons_of_mem _ List.mem_cons_self)).2.2
    have hy : y ≠ 0 := fun h => hQ (by change env "a" + env "c" * y = 0; simp [h, ha])
    exact finish false hc' ((defined_inv L).mpr ⟨hY, hy⟩) (by simp [kernel, y, ha])
  · have ha : env "a" ≠ 0 := by simpa [evalWithPowers] using (hc _ List.mem_cons_self).2.2
    have hscale : env "a" * (1 + env "c" / env "a" * y) = env "a" + env "c" * y := by
      field_simp
    have hyn : 1 + env "c" / env "a" * y ≠ 0 := by
      intro h
      rw [h, mul_zero] at hscale
      exact hQ hscale.symm
    have he : evalWithPowers I P ρ (kernel Y true) = 1 + env "c" / env "a" * y := by
      simp [kernel, evalWithPowers, ρ, y, Function.update]
    have hK : DefinedWithPowers I P ρ (inv (kernel Y true)) :=
      (defined_inv L).mpr ⟨⟨trivial, ⟨⟨trivial, trivial, by simpa [ρ, evalWithPowers] using ha⟩, hY⟩⟩,
        by rwa [he]⟩
    exact finish true ha hK (by simpa [he] using hscale)

/-- Keep the written integrand, and change only the formula and chart tests. -/
def chart (r : CalculusRule) (W Y : Expr) (id : String) (hasIntercept : Bool) : CalculusRule :=
  { r with
    id := id
    conditions := condition hasIntercept
    result := result hasIntercept
    integrals := integrals W Y hasIntercept }

/-- The original reciprocal excludes the zero polynomial at every regular
point, so its two coefficient charts cover the written source. -/
theorem covered_real {r : CalculusRule} {W Y : Expr} {aId cId : String}
    (hx : r.x = "x") (hbody : r.body = source W Y) (hcut : r.offCutReal = [] ∧ r.excluded = [])
    (sample : ∃ (E : HeadInterpretation ℝ) (env : String → ℝ) (t : ℝ),
      E.Admits HeadSemantics.real [] ∧ (CoverageReading.real E).SourceAt r env t) :
    r.CoveredByVariants [] [chart r W Y aId true, chart r W Y cId false] .real := by
  refine ⟨by simp, ?_, sample, ?_⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t ht
    have hF := ht.2.self_of_nhds
    change DefinedWithPowers _ _ _ r.body at hF
    rw [hbody, hx] at hF
    have hQ := ((defined_inv (InterpretationLaws.realWithHeads E)).mp hF.2).2
    have hd : ∀ j id, ∀ᶠ u in 𝓝 t, (CoverageReading.real E).defined (chart r W Y id j)
        (Function.update env r.x u)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body (chart r W Y id j).offCutReal) (chart r W Y id j).excluded) := by
      intro j id
      simpa only [chart, hcut.1, hcut.2, undefinedOnBranchCutsOf, undefinedAtZerosOf, CoverageReading.real] using ht.2
    by_cases ha : env "a" = 0
    · have hc : env "c" ≠ 0 := by
        intro hz
        exact hQ (by simp [denom, evalWithPowers, Function.update, ha, hz])
      refine ⟨chart r W Y cId false, by simp, ?_, hd false cId⟩
      intro cond hh
      simp only [chart, condition, Bool.false_eq_true, ite_false, List.mem_cons, List.mem_nil_iff, or_false] at hh
      rcases hh with rfl | rfl
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hc
    · refine ⟨chart r W Y aId true, by simp, ?_, hd true aId⟩
      intro cond hh
      simp only [chart, condition, ite_true, List.mem_singleton] at hh
      subst cond
      simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha

end OSR.Toolkit.NormalizedWeightedBinomialReciprocal
