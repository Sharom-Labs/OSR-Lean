module

public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules001To048AndUnreleasedRules025To040AndVersion4_16Rules007To018
public import OSR.Toolkit.VariantCoverage

@[expose] public section

/-! # Quartic polynomial weights at a zero resultant

Both release parents divide by a resultant of `d+e*x²` and the quartic.
The replacement raises the order of `d+e*x²` without that division. The
residual uses the same polynomial coefficients and square-root branch as
its source. A separate homogeneous chart handles `d=0`.
-/

namespace OSR.Rubi.QuarticPolynomialWeightOrderRaising
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev divE := Expr.app2 .div
abbrev powE := Expr.pow
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev q := v "q"
abbrev xSquare := powE x (z 2)
abbrev xFourth := powE x (z 4)
abbrev weightBase := add d (mul e xSquare)
abbrev shifted := powE weightBase (add q (z 1))
abbrev quarticBase (full : Bool) := add (if full then add a (mul b xSquare) else a) (mul c xFourth)
abbrev radical (full : Bool) := Expr.app2 .root (quarticBase full) (z 2)
abbrev polynomialWeight := Expr.fn "P4x" (.args [xSquare])
abbrev coeff (j : Int) := Expr.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [polynomialWeight]) (.args [z j])
abbrev polynomialWeightDerivative := add (mul (mul (z 2) (coeff 2)) x) (mul (mul (z 4) (coeff 4)) (powE x (z 3)))
abbrev quarticDerivative (full : Bool) := if full then
  add (mul (mul (z 2) b) x) (mul (mul (z 4) c) (powE x (z 3)))
  else mul (mul (z 4) c) (powE x (z 3))
abbrev rootQuotient (full : Bool) := divE polynomialWeight (radical full)
abbrev rootQuotientDerivative (full : Bool) := divE (sub polynomialWeightDerivative (mul polynomialWeight (divE (quarticDerivative full) (mul (z 2) (quarticBase full))))) (radical full)

abbrev rule3 := rubi01_02_02_07Rule003QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticTrinomialReduction
abbrev rule4 := rubi01_02_02_07Rule004QuadraticBinomialPowerTimesPolynomialInXSquaredOverSqrtQuarticBinomialReduction
abbrev parent (full : Bool) := if full then rule3 else rule4
abbrev polynomialTests (full : Bool) := (parent full).conditions.take 2
abbrev writtenTests (full : Bool) := polynomialTests full ++ [.int q, .gt (z (-1)) q]

def asPrinted (full : Bool) : CalculusRule := { parent full with
  id := (parent full).id ++ "AsPrinted"
  conditions := writtenTests full }

abbrev den (homogeneous : Bool) := mul (mul (if homogeneous then z 2 else z (-2))
  (if homogeneous then e else d)) (add q (z 1))
abbrev primitive (full homogeneous : Bool) := mul
  (if homogeneous then divE (rootQuotient full) x else mul x (rootQuotient full)) shifted
abbrev residual (full homogeneous : Bool) := mul shifted (if homogeneous then
  sub (divE (rootQuotientDerivative full) x) (divE (rootQuotient full) xSquare)
  else add (mul (add (mul (z 2) q) (z 3)) (rootQuotient full)) (mul x (rootQuotientDerivative full)))

/-- No resultant test. The source supplies every varying denominator except
`x`; in the homogeneous chart the quadratic power supplies that too. -/
def raiseWeight (full homogeneous : Bool) : CalculusRule := { parent full with
  id := (parent full).id ++ (if homogeneous then "RaiseWeightAtZeroIntercept" else "RaiseWeightWithoutResultant")
  conditions := polynomialTests full ++
    (if homogeneous then [.eq d (z 0)] else []) ++ [.ne (den homogeneous) (z 0)]
  result := add (mul (divE (z 1) (den homogeneous)) (primitive full homogeneous))
    (mul (divE (z (-1)) (den homogeneous)) (v "I1"))
  integrals := [("I1", residual full homogeneous)]
  offCutReal := []
  offCutComplex := []
  excluded := [] }

/-- The source, variable and independent parameters do not change charts. -/
theorem charts_keep_source (full : Bool) :
    ∀ r ∈ [raiseWeight full false, raiseWeight full true],
      r.x = (asPrinted full).x ∧ r.body = (asPrinted full).body ∧
      r.independent = (asPrinted full).independent := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩

/-- A fixed chart uses only coefficients read by the existing polynomial
heads; the printed result itself is left unchanged in `asPrinted`. -/
theorem charts_keep_legacyId (full homogeneous : Bool) :
    (raiseWeight full homogeneous).legacyId = (parent full).legacyId := rfl

/-- The corrected result evaluates the residual with a constant coefficient,
without placing any branch or zero restrictions inside the source integrand. -/
theorem chart_has_no_exclusions (full homogeneous : Bool) :
    (raiseWeight full homogeneous).excluded = [] ∧
      (raiseWeight full homogeneous).offCutReal = [] ∧
      (raiseWeight full homogeneous).offCutComplex = [] := ⟨rfl, rfl, rfl⟩

/-- Both fields reduce to the same chart selection. The supplied readers
must justify the order test and nonzero source base at the actual source
point, and transfer the local source premise to the chosen chart. -/
theorem select_chart {K : Type} [NontriviallyNormedField K] [CharZero K]
    (R : CoverageReading K) (full : Bool)
    (order_nonzero : ∀ env t, R.SourceAt (asPrinted full) env t → env "q" + 1 ≠ 0)
    (zero_intercept : ∀ env t, R.SourceAt (asPrinted full) env t → env "d" = 0 → env "e" ≠ 0)
    (testEq : ∀ env, env "d" = 0 → R.condition env (.eq d (z 0)))
    (testNe : ∀ env (homogeneous : Bool),
      (if homogeneous then 2*env "e" else -2*env "d") * (env "q"+1) ≠ 0 →
        R.condition env (.ne (den homogeneous) (z 0)))
    (transfer : ∀ env t, R.SourceAt (asPrinted full) env t → ∀ homogeneous : Bool,
      ∀ᶠ u in nhds t, R.defined (raiseWeight full homogeneous)
        (Function.update env (raiseWeight full homogeneous).x u)
        (undefinedAtZerosOf
          (undefinedOnBranchCutsOf (raiseWeight full homogeneous).body (R.cuts (raiseWeight full homogeneous)))
          (raiseWeight full homogeneous).excluded)) :
    R.CoversAt (asPrinted full) [raiseWeight full false, raiseWeight full true] := by
  intro env t h
  have hq := order_nonzero env t h
  have hp : ∀ s ∈ polynomialTests full, R.condition env s := by
    intro s hs
    exact h.1 s (List.mem_append_left _ hs)
  rcases eq_or_ne (env "d") 0 with hz | hn
  · refine ⟨raiseWeight full true, by simp, ?_, transfer env t h true⟩
    intro s hs
    have he := zero_intercept env t h hz
    simp only [raiseWeight, ite_true, List.mem_append, List.mem_singleton, or_assoc] at hs
    rcases hs with hs | rfl | rfl
    · exact hp s hs
    · exact testEq env hz
    · exact testNe env true (mul_ne_zero (mul_ne_zero two_ne_zero he) hq)
  · refine ⟨raiseWeight full false, by simp, ?_, transfer env t h false⟩
    intro s hs
    simp only [raiseWeight, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append,
      List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact hp s hs
    · exact testNe env false (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hn) hq)

end OSR.Rubi.QuarticPolynomialWeightOrderRaising
