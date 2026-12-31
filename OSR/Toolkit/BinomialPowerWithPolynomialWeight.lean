module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Polynomial weights in the coordinate of a binomial power

For nonzero slope, express the weight as a quadratic polynomial in the
binomial and shift the power by integers. At zero slope, extract the
unchanged constant power and integrate the three monomials separately.
Neither case uses a divisor depending on the exponents, and both leave
the source, including its principal-power domains, unchanged.
-/

namespace OSR.Toolkit.BinomialPowerWithPolynomialWeight

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (u : Expr) := Expr.pow u (z (-1))
abbrev a := v "a"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev q := v "q"
abbrev x := v "x"
abbrev xN := Expr.pow x (v "n")
abbrev xTwoN := Expr.pow x (v "n2")
abbrev base := add d (mul e xN)
abbrev affineOrder : Condition := .eq (v "n2") (mul (z 2) (v "n"))
abbrev movingTests := [affineOrder, Condition.ne e (z 0)]
abbrev stationaryTests := [Condition.eq e (z 0)]

def weightedSource (full : Bool) : Expr :=
  mul (.pow base q) (if full then add (add a (mul (v "b") xN)) (mul c xTwoN)
    else add a (mul c xTwoN))

def movingResult (full : Bool) : Expr :=
  let u := if full then mul (v "b") (inv e) else z 0
  let w := mul c (.pow e (z (-2)))
  add (add (mul (add (add a (mul (z (-1)) (mul u d))) (mul w (.pow d (z 2)))) (v "I0"))
    (mul (add u (mul (z (-2)) (mul w d))) (v "I1"))) (mul w (v "I2"))

abbrev movingIntegrals : List (String × Expr) :=
  [("I0", .pow base q), ("I1", .pow base (add q (z 1))), ("I2", .pow base (add q (z 2)))]

def stationaryResult (full : Bool) : Expr :=
  mul (.pow d q) (add (if full then add (mul a (v "I0")) (mul (v "b") (v "I1")) else mul a (v "I0"))
    (mul c (v "I2")))

abbrev stationaryIntegrals : List (String × Expr) := [("I0", z 1), ("I1", xN), ("I2", xTwoN)]

local macro "weight_read" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [movingTests, stationaryTests, weightedSource, movingResult, stationaryResult, movingIntegrals,
    stationaryIntegrals, affineOrder, a, c, d, e, q, x, xN, xTwoN, base, v, z, mul, add, inv,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed,
    assignmentWithIntegrals, Function.update] $loc)

variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

/-- At nonzero slope, the three residuals are powers of the original binomial. -/
theorem moving (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" movingTests (weightedSource full)
      (movingResult full) movingIntegrals := by
  have hp : ∀ env : String → K, AllConditionsHold I P env movingTests → ∀ t,
      TermIsDefined I P (Function.update env "x" t) (.pow base q) →
      P.pow t (env "n2") = P.pow t (env "n") ^ 2 ∧
        P.powDefined (env "d" + env "e" * P.pow t (env "n")) (env "q" + 1) ∧
        P.powDefined (env "d" + env "e" * P.pow t (env "n")) (env "q" + 2) := by
    intro env hc t hT
    weight_read at hc hT
    have h := L.shift (v := t) (e := env "n2") (r := P.pow t (env "n") ^ 2) 2 0 hT.1 rfl
      (by rw [hc.1]; push_cast; ring) (by simp [zpow_ofNat])
    exact ⟨h.2, L.pow.defined_add_one hT.2, L.pow.defined_add_two hT.2⟩
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t hF => ?_
  have hT : TermIsDefined I P (Function.update env "x" t) (.pow base q) := hF.1
  obtain ⟨hsq, h1, h2⟩ := hp env hc t hT
  weight_read at hc hT
  have hB := L.pow.ne_zero _ _ hT.2
  have hFirst := L.pow.pow_add_one (env "q") hB
  have hSecond := L.pow.pow_add_two (env "q") hB
  cases full <;> weight_read at hF ⊢
  all_goals
    simp only [hT.1, hT.2, h1, h2, hc.2, not_false_eq_true, true_and, and_true]
    rw [hFirst, hSecond, hsq]
    field_simp [hc.2]
    ring


/-- At zero slope there is no division by an exponent or by a coefficient. -/
theorem stationary (L : InterpretationLaws I P) (full : Bool) :
    ReductionHoldsForAllExponents I P "x" stationaryTests (weightedSource full)
      (stationaryResult full) stationaryIntegrals := by
  refine L.reductionHolds_of_linear_combination (by cases full <;> decide) fun env hc t hF => ?_
  have hT : TermIsDefined I P (Function.update env "x" t) (.pow base q) := hF.1
  weight_read at hc hT
  rw [hc, zero_mul, add_zero] at hT
  cases full <;> weight_read at hF ⊢
  all_goals simp_all

end OSR.Toolkit.BinomialPowerWithPolynomialWeight
