module

public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules015To099
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionGivenDerivative

@[expose] public section

/-! # Raising the outer binomial order without evaluating at its root

The four historical recurrences take a power of the quadratic evaluated
at the binomial's root. That point need not belong to the source domain
and its value is not needed for a recurrence. Integrate by parts using
`(d+e*x^n)^(q+1)` and differentiate the other factors at the source point.
For a stationary binomial the entire binomial power is a constant weight.
-/
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ResidualWithoutRootEvaluation

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 BinaryOperation.add
abbrev sub := Expr.app2 BinaryOperation.sub
abbrev mul := Expr.app2 BinaryOperation.mul
abbrev divE := Expr.app2 BinaryOperation.div
abbrev neg := Expr.app1 UnaryOperation.neg
abbrev powE := Expr.pow
abbrev x := v "x"
abbrev m := v "m"
abbrev n := v "n"
abbrev n2 := v "n2"
abbrev q := v "q"
abbrev p := v "p"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev nPower := powE x n
abbrev doubleNPower := powE x n2
abbrev monomialPower := powE x m
abbrev binomial := add d (mul e nPower)
abbrev binomialPower := powE binomial q
abbrev binomialNextPower := powE binomial (add q (z 1))
abbrev quadratic (full : Bool) := add (if full then add a (mul b nPower) else a) (mul c doubleNPower)
abbrev quadraticPower (full : Bool) := powE (quadratic full) p
abbrev source (full : Bool) := mul (mul monomialPower binomialPower) (quadraticPower full)
abbrev scaledQuadraticDerivative (full : Bool) := add (if full then mul (mul b n) nPower else z 0) (mul (mul c n2) doubleNPower)
abbrev den := mul (mul e n) (add q (z 1))
abbrev coeff := divE (z 1) den
abbrev boundary (full : Bool) := mul coeff (mul (mul x (divE (mul monomialPower (quadraticPower full)) nPower)) binomialNextPower)
abbrev residual (full : Bool) := mul (mul (divE (mul monomialPower (quadraticPower full)) nPower) binomialNextPower)
  (add (sub (add m (z 1)) n) (divE (mul p (scaledQuadraticDerivative full)) (quadratic full)))

abbrev movingTests : List Condition := [.ne den (z 0)]
abbrev stationaryTests : List Condition := [.eq e (z 0)]

/-- General weighted binomial order raising. The two powers of `x` in
    the quadratic need not be related, because each is differentiated
    at its own written exponent. -/
def byParts (r : CalculusRule) (full : Bool) : CalculusRule := { r with
  id := r.id ++ "ByPartsWithoutRootEvaluation"
  conditions := movingTests
  result := add (boundary full) (mul (neg coeff) (v "I1"))
  integrals := [("I1", residual full)]
  offCutReal := []
  offCutComplex := []
  excluded := [] }

/-- The stationary replacement retains the two other powers literally. -/
def atStationary (r : CalculusRule) (full : Bool) : CalculusRule := { r with
  id := r.id ++ "AtStationaryBinomialAsListed"
  conditions := stationaryTests
  result := mul (powE d q) (v "I1")
  integrals := [("I1", mul monomialPower (quadraticPower full))]
  offCutReal := []
  offCutComplex := []
  excluded := [] }

section
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
  {I : FieldInterpretation K} {P : PowerExtension I}

/-- Numerical part of the proof. No powers at a different argument are
    assumed, and `q+1` is an integer shift at the original base. -/
theorem boundary_derivative (laws : InterpretationLaws I P)
    {a b c d e m n n2 p q t : K}
    (hden : e*n*(q+1) ≠ 0) (hm : P.powDefined t m)
    (hn : P.powDefined t n) (hn2 : P.powDefined t n2)
    (hU : P.powDefined (d + e*P.pow t n) q)
    (hQ : P.powDefined (a+b*P.pow t n+c*P.pow t n2) p) :
    let nPower := fun u => P.pow u n
    let binomial := fun u => d+e*nPower u
    let quadratic := fun u => a+b*nPower u+c*P.pow u n2
    let A := fun u => P.pow u m * P.pow (quadratic u) p / nPower u
    let R := A t * P.pow (binomial t) (q+1) * (m+1-n+p*(b*n*nPower t+c*n2*P.pow t n2)/quadratic t)
    let C := 1/(e*n*(q+1))
    HasDerivAt (fun u => C * (u*A u*P.pow (binomial u) (q+1)))
      (P.pow t m * P.pow (binomial t) q * P.pow (quadratic t) p + C*R) t := by
  dsimp only
  let D := laws.pow
  let nPower := fun u => P.pow u n
  let binomial := fun u => d+e*nPower u
  let quadratic := fun u => a+b*nPower u+c*P.pow u n2
  let A := fun u => P.pow u m * P.pow (quadratic u) p / nPower u
  have ht := D.ne_zero _ _ hm
  have hx := D.ne_zero _ _ hU
  have hn0 : nPower t ≠ 0 := laws.pow_ne hn
  have hQ0 := D.ne_zero _ _ hQ
  have dX := D.hasDerivAt_pow_div hn
  have dY := D.hasDerivAt_pow_div hn2
  have dU := (dX.const_mul e).const_add d
  have dQ := ((dX.const_mul b).const_add a).fun_add (dY.const_mul c)
  have dM := D.hasDerivAt_pow_div hm
  have dV := D.hasDerivAt_comp_div (f := quadratic) hQ dQ
  have h1 := D.defined_add_one hU
  have d1 := D.hasDerivAt_comp_div (f := binomial) h1 dU
  have shift : P.pow (binomial t) (q+1) = P.pow (binomial t) q * binomial t := by
    simpa using D.pow_eq_pow_mul_zpow (q := q+1) 1 hx (by simp)
  have dA := (dM.fun_mul dV).fun_div dX hn0
  have d := (((hasDerivAt_id' t).fun_mul dA).fun_mul d1).const_mul (1/(e*n*(q+1)))
  refine d.congr_deriv ?_
  rw [shift]
  dsimp [nPower] at hn0
  dsimp only [nPower, binomial, quadratic, A]
  have he0 : e ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hden).1).1
  have hn1 : n ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hden).1).2
  have hq1 : q + 1 ≠ 0 := (mul_ne_zero_iff.mp hden).2
  field_simp [ht, hx, hn0, hQ0, he0, hn1, hq1]
  ring
/-- A single expression proof for both numerator types and both signs of `m`. -/
theorem moving_holds (laws : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" movingTests (source full)
      (add (boundary full) (mul (neg coeff) (v "I1"))) [("I1", residual full)] := by
  refine laws.reduction_holds_of_given_derivative (by cases full <;> decide) fun env hcs t hF => ?_
  let B := if full then env "b" else 0
  let XT := fun u => P.pow u (env "n")
  let YT := fun u => P.pow u (env "n2")
  let UT := fun u => env "d"+env "e"*XT u
  let QT := fun u => env "a"+B*XT u+env "c"*YT u
  let AT := fun u => P.pow u (env "m") * P.pow (QT u) (env "p") / XT u
  let T := env "e"*env "n"*(env "q"+1)
  let CT := 1/T
  let RT := AT t*P.pow (UT t) (env "q"+1)*
    (env "m"+1-env "n"+env "p"*(B*env "n"*XT t+env "c"*env "n2"*YT t)/QT t)
  have hT : T ≠ 0 := by
    simpa [T, den, e, n, q, z, v, add, mul, exprValue, evalWithPowers] using hcs.1.2.2
  have hx : P.powDefined t (env "m") ∧ P.powDefined t (env "n") ∧
      P.powDefined t (env "n2") ∧ P.powDefined (UT t) (env "q") ∧ P.powDefined (QT t) (env "p") := by
    cases full <;>
      simp [source, monomialPower, binomialPower, quadraticPower, quadratic, binomial, nPower, doubleNPower, XT, YT, UT, QT, B, TermIsDefined, Expr.closed,
        exprValue, x, m, n, n2, q, p, a, b, c, d, e, v, z, add, mul, powE] at hF ⊢ <;> tauto
  obtain ⟨hm, hn, hn2, hU, hQ⟩ := hx
  have hplus := laws.pow.defined_add_one hU
  have hn0 := laws.pow_ne hn
  have hQ0 := laws.pow.ne_zero _ _ hQ
  have hder := boundary_derivative laws hT hm hn hn2 hU hQ
  refine ⟨P.pow t (env "m")*P.pow (UT t) (env "q")*P.pow (QT t) (env "p") + CT*RT, ?_, ?_, ?_, ?_⟩
  · cases full <;>
      simpa [boundary, coeff, den, monomialPower, binomialNextPower, quadraticPower, quadratic, binomial, nPower, doubleNPower, XT, YT, UT, QT, AT, CT, T, RT, B,
        x, m, n, n2, q, p, a, b, c, d, e, v, z, mul, add, divE, powE, exprValue, evalWithPowers]
        using hder
  · exact laws.hasDerivAt_zero_of_isConstantCoefficient (by decide) _ _
  · cases full <;>
      simp [boundary, coeff, den, monomialPower, binomialNextPower, quadraticPower, quadratic, binomial, nPower, doubleNPower, XT, YT, UT, QT, AT, CT, T, RT, B,
        residual, scaledQuadraticDerivative, x, m, n, n2, q, p, a, b, c, d, e, v, z, mul, add, sub, divE, neg, powE,
        TermIsDefined, DefinedWithPowers, Expr.closed, exprValue, evalWithPowers] at hm hn hn2 hQ hplus hn0 hQ0 hT ⊢ <;> tauto
  · have eq : P.pow t (env "m")*P.pow (UT t) (env "q")*P.pow (QT t) (env "p") + CT*RT + (-CT)*RT =
        P.pow t (env "m")*P.pow (UT t) (env "q")*P.pow (QT t) (env "p") := by ring
    cases full <;>
      simpa [source, residual, scaledQuadraticDerivative, coeff, den, monomialPower, binomialPower, binomialNextPower, quadraticPower, quadratic, binomial, nPower, doubleNPower, XT, YT, UT, QT, AT,
        CT, T, RT, B, x, m, n, n2, q, p, a, b, c, d, e, v, z, mul, add, sub, divE, neg, powE,
        exprValue, evalWithPowers] using eq

/-- The remaining factors are unchanged, even if `d` is on a cut:
    definedness of the constant power is inherited from the source. -/
theorem stationary_holds (laws : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" stationaryTests (source full)
      (mul (powE d q) (v "I1")) [("I1", mul monomialPower (quadraticPower full))] := by
  refine laws.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t hF => ?_
  have hz : env "e" = 0 := by
    simpa [e, z, v, exprValue, evalWithPowers] using hc.1.2.2
  simp [source, AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, Expr.closed, exprValue,
    monomialPower, binomialPower, binomial, nPower, d, e, x, m, n, q, v, z, add, mul, powE, hz] at hF ⊢
  exact ⟨by tauto, by tauto, by ring⟩

end

abbrev rule15 := rubi01_02_03_04Rule015XPowerTimesBinomialPowerTimesTrinomialPowerReduction
abbrev rule16 := rubi01_02_03_04Rule016XPowerTimesTwoBinomialPowersReduction
abbrev rule17 := rubi01_02_03_04Rule017XPowerTimesBinomialPowerTimesTrinomialPowerReduction
abbrev rule18 := rubi01_02_03_04Rule018XPowerTimesTwoBinomialPowersReduction
abbrev parent (positiveM full : Bool) := if positiveM then (if full then rule15 else rule16)
  else if full then rule17 else rule18

/-- Attach the two shared real reductions to all four source statements. -/
theorem family_holds_real (positiveM full : Bool) :
    (byParts (parent positiveM full) full).HoldsForAllExponents .real ∧
    (atStationary (parent positiveM full) full).HoldsForAllExponents .real := by
  cases positiveM <;> cases full <;>
    refine ⟨.of_off_all_cuts_real ?_, .of_off_all_cuts_real ?_⟩ <;>
    first | exact moving_holds InterpretationLaws.real false
          | exact moving_holds InterpretationLaws.real true
          | exact stationary_holds InterpretationLaws.real false
          | exact stationary_holds InterpretationLaws.real true

/-- The complex moving chart preserves every principal branch. The
    stationary chart does not impose a cut on the constant weight. -/
theorem family_holds_complex (positiveM full : Bool) :
    (byParts (parent positiveM full) full).HoldsForAllExponents .complex ∧
    (atStationary (parent positiveM full) full).HoldsForAllExponents .complex := by
  cases positiveM <;> cases full <;>
    refine ⟨.of_off_all_cuts (by decide) ?_, .of_off_all_cuts (by decide) ?_⟩ <;>
    first | exact moving_holds InterpretationLaws.complex false
          | exact moving_holds InterpretationLaws.complex true
          | exact stationary_holds InterpretationLaws.complex false
          | exact stationary_holds InterpretationLaws.complex true

abbrev disc := add (powE b (z 2)) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev orderTests (positiveM full : Bool) : List Condition :=
  [.eq n2 (mul (z 2) n), .int n, .gt n (z 0), .int p, .gt p (z 0),
    .int q, .gt (z (-1)) q, .int m, if positiveM then .gt m (z 0) else .gt (z 0) m] ++
  (if full then [.ne disc (z 0)] else [])

/-- The written selectors, indexed by the exact source IDs #21–24.
    The printed remainder call is still in the result, untouched. -/
def atWrittenConditions (r : CalculusRule) (positiveM full : Bool) : CalculusRule := { r with
  id := r.id ++ "AsPrinted"
  conditions := orderTests positiveM full
  offCutComplex := []
  offCutReal := []
  excluded := [] }

abbrev asPrinted (positiveM full : Bool) := atWrittenConditions (parent positiveM full) positiveM full

/-- The order bounds imply nonzero `n` and `q+1`. Consequently `e` is
    the only possible zero divisor of the new moving-chart coefficient. -/
theorem numeric_partition {K : Type} [Field K] {n q e : K} (hn : n ≠ 0) (hq : q ≠ -1) :
    e = 0 ∨ e*n*(q+1) ≠ 0 := by
  rcases eq_or_ne e 0 with he | he
  · exact .inl he
  · exact .inr (mul_ne_zero (mul_ne_zero he hn) (fun h => hq (by linear_combination h)))

/-- Both signs of `m` admit a witness where the printed divisor is zero.
    The negative choice is `m=-1`, not `m=-2`: the stationary exponent
    `2p+(m-r)/n` is still positive, so this is not a `0^0` convention. -/
theorem stationary_sample (positiveM : Bool) :
    let m : ℤ := if positiveM then 1 else -1
    m % 1 = 0 ∧ 0 < 2*1+(m-m%1)/1 ∧ (1 : ℤ)^2-4*1*1 ≠ 0 ∧
    (0 : ℚ)^(2*1+(m-m%1)/1) = 0 := by
  cases positiveM <;> decide

/-- The specialized source bases all have values on a neighborhood of 1.
    In both numerator patterns the binomial weight is the constant 1. -/
theorem stationary_sample_domain (full : Bool) : ∀ᶠ t : ℝ in 𝓝 1,
    0 < t ∧ 0 < 1 + (if full then t else 0) + t^2 := by
  filter_upwards [lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
  refine ⟨ht, ?_⟩
  cases full <;> simp only [Bool.false_eq_true, ite_false, ite_true, add_zero]
  · exact add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg t)
  · exact add_pos_of_pos_of_nonneg (add_pos zero_lt_one ht) (sq_nonneg t)

private theorem covers_at {K : Type} [NontriviallyNormedField K]
    (R : CoverageReading K) (positiveM full : Bool)
    (order : ∀ env t, R.SourceAt (asPrinted positiveM full) env t → env "n" ≠ 0 ∧ env "q" ≠ -1)
    (moving : ∀ env, env "e"*env "n"*(env "q"+1) ≠ 0 → R.condition env (.ne den (z 0)))
    (stationary : ∀ env, env "e" = 0 → R.condition env (.eq e (z 0)))
    (transfer : ∀ env t, R.SourceAt (asPrinted positiveM full) env t → ∀ r ∈
      [byParts (parent positiveM full) full, atStationary (parent positiveM full) full],
      ∀ᶠ u in 𝓝 t, R.defined r (Function.update env r.x u)
        (undefinedAtZerosOf (undefinedOnBranchCutsOf r.body (R.cuts r)) r.excluded)) :
    R.CoversAt (asPrinted positiveM full) [byParts (parent positiveM full) full, atStationary (parent positiveM full) full] := by
  intro env t ht
  obtain ⟨hn, hq⟩ := order env t ht
  rcases numeric_partition (e := env "e") hn hq with h | h
  · refine ⟨atStationary (parent positiveM full) full, by simp, ?_, transfer env t ht _ (by simp)⟩
    intro s hs
    rw [show s = .eq e (z 0) from List.mem_singleton.mp hs]
    exact stationary env h
  · refine ⟨byParts (parent positiveM full) full, by simp, ?_, transfer env t ht _ (by simp)⟩
    intro s hs
    rw [show s = .ne den (z 0) from List.mem_singleton.mp hs]
    exact moving env h

theorem real_covers_at (E : HeadInterpretation ℝ) (positiveM full : Bool) :
    (CoverageReading.real E).CoversAt (asPrinted positiveM full)
      [byParts (parent positiveM full) full, atStationary (parent positiveM full) full] := by
  refine covers_at (.real E) positiveM full ?_ (fun env h => ⟨?_, trivial, ?_⟩) (fun env h => ⟨trivial, trivial, ?_⟩) ?_
  · intro env t ht
    have hn := (ht.1 (.gt n (z 0)) (by simp [asPrinted, atWrittenConditions, orderTests])).2.2
    have hq := (ht.1 (.gt (z (-1)) q) (by simp [asPrinted, atWrittenConditions, orderTests])).2.2
    exact ⟨ne_of_gt (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, evalWithPowers] using hn),
      ne_of_lt (by simpa [FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, evalWithPowers] using hq)⟩
  · exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  · simpa [den, e, n, q, z, v, add, mul, evalWithPowers] using h
  · simpa [e, z, v, evalWithPowers] using h
  · intro env t ht r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ht.2

theorem complex_covers_at (E : HeadInterpretation ℂ) (positiveM full : Bool) :
    (CoverageReading.complex E).CoversAt (asPrinted positiveM full)
      [byParts (parent positiveM full) full, atStationary (parent positiveM full) full] := by
  refine covers_at (.complex E) positiveM full ?_ (fun env h => ⟨?_, trivial, ?_⟩) (fun env h => ⟨trivial, trivial, ?_⟩) ?_
  · intro env t ht
    have hn : 0 < (env "n").re := by
      simpa [z, evalWithPowers] using (ht.1 (.gt n (z 0)) (by simp [asPrinted, atWrittenConditions, orderTests])).2.2.2.2
    have hq : (env "q").re < (-1 : ℝ) := by
      simpa [z, evalWithPowers] using (ht.1 (.gt (z (-1)) q) (by simp [asPrinted, atWrittenConditions, orderTests])).2.2.2.2
    exact ⟨fun h => (ne_of_gt hn) (by simpa [h]), fun h => (ne_of_lt hq) (by simpa [h])⟩
  · exact ⟨⟨trivial, trivial⟩, trivial, trivial⟩
  · simpa [den, e, n, q, z, v, add, mul, evalWithPowers] using h
  · simpa [e, z, v, evalWithPowers] using h
  · intro env t ht r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> cases positiveM <;> cases full <;> exact ht.2

end ResidualWithoutRootEvaluation
end OSR.Rubi
