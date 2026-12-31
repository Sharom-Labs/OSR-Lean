module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Half-integer affine powers over quadratic radicals

The written coordinate assumes a real discriminant root. Taking the
square root of the affine factor instead requires only positivity
supplied by the original power. The pulled-back denominator is the
same quadratic evaluated at the inverse coordinate.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace HalfAffineSquareCharts

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev pow := Expr.pow
abbrev squareExpr (K : Expr) := pow K (z 2)
abbrev inv (K : Expr) := pow K (z (-1))
abbrev neg (K : Expr) := mul (z (-1)) K
abbrev root (K : Expr) := Expr.app2 .root K (z 2)
abbrev linear := add (v "d") (mul (v "e") (v "x"))
abbrev quadraticExpr (full : Bool) (X : Expr) :=
  add (if full then add (v "a") (mul (v "b") X) else v "a") (mul (v "c") (squareExpr X))
abbrev source (full : Bool) := mul (pow linear (v "m")) (inv (root (quadraticExpr full (v "x"))))
abbrev halfTest : Condition := .eq (squareExpr (v "m")) (mul (z 1) (inv (z 4)))
abbrev discriminant := add (squareExpr (v "b")) (mul (mul (mul (z (-1)) (z 4)) (v "a")) (v "c"))
abbrev balance (full : Bool) := add
  (if full then add (mul (v "c") (squareExpr (v "d"))) (neg (mul (mul (v "b") (v "d")) (v "e")))
   else mul (v "c") (squareExpr (v "d"))) (mul (v "a") (squareExpr (v "e")))
abbrev written (full : Bool) : List Condition :=
  halfTest :: .ne (balance full) (z 0) ::
    (if full then [.ne discriminant (z 0), .ne (add (mul (mul (z 2) (v "c")) (v "d"))
      (neg (mul (v "b") (v "e")))) (z 0)] else [])

abbrev pullback := mul (add (squareExpr (v "x")) (neg (v "d"))) (inv (v "e"))
abbrev squareResidual (full : Bool) := mul
  (pow (v "x") (add (mul (z 2) (v "m")) (z 1))) (inv (root (quadraticExpr full pullback)))

def squareChart (r : CalculusRule) (full : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "ByAffineSquareRoot", conditions := [halfTest, .ne (v "e") (z 0)],
    result := mul (mul (z 2) (inv (v "e"))) (v "I1"),
    integrals := [("I1", squareResidual full)], substs := [("I1", root linear)],
    excluded := [], offCutReal := [], offCutComplex := []}

def stationaryChart (r : CalculusRule) (full : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "WithConstantWeight", shape := .antiderivRec,
    conditions := [.eq (v "e") (z 0)], result := mul (pow (v "d") (v "m")) (v "I1"),
    integrals := [("I1", inv (root (quadraticExpr full (v "x"))))], substs := [],
    excluded := [], offCutReal := [], offCutComplex := []}

end HalfAffineSquareCharts

open HalfAffineSquareCharts

/-- An order whose square is a quarter is never an integer. -/
private theorem not_integer {m : ℝ} (hm : m^2 = 4⁻¹) (k : ℤ) : m ≠ k := by
  intro h
  have hc : ((4*k^2 : ℤ) : ℝ) = 1 := by push_cast; rw [← h, hm]; norm_num
  have hk : (4*k^2 : ℤ) = 1 := by exact_mod_cast hc
  omega

/-- The transformed weight incorporates the inverse Jacobian, factoring
out only `2/e`. This identity holds for both half-orders. -/
private theorem half_jacobian {U G m e : ℝ} (hU : 0 < U) (he : e ≠ 0) :
    U^m * (√G)⁻¹ = (2*e⁻¹) * (((√U) ^ (2*m+1) * (√G)⁻¹) * (e*(2*√U)⁻¹)) := by
  have hp : (√U) ^ (2*m+1) = U^m * √U := by
    have hh : (√U) ^ (2*m) = U^m := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hU.le]
      congr 1
      ring
    rw [Real.rpow_add (Real.sqrt_pos.2 hU), Real.rpow_one, hh]
  rw [hp]
  field_simp [(Real.sqrt_pos.2 hU).ne', he]

private theorem affine_inverse {d e u : ℝ} (he : e ≠ 0) (h : 0 < d+e*u) :
    ((√(d+e*u))^2 + -1*d)*e⁻¹ = u := by
  rw [Real.sq_sqrt h.le]
  field_simp; ring

/-- The square coordinate uses positivity already required by the half-order affine power. -/
theorem half_affine_square_chart_holds (r : CalculusRule) (full : Bool)
    (hx : r.x = "x") (hs : r.shape = .antiderivSubst) (hb : r.body = source full) :
    (squareChart r full).HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simp only [squareChart, CalculusRule.HoldsOffAllCuts, hx, hs, hb]
  let L := InterpretationLaws.real
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t ht => ?_
  let A (u : ℝ) := env "d" + env "e"*u
  let B (u : ℝ) := if full then env "a"+env "b"*u+env "c"*u^2 else env "a"+env "c"*u^2
  have hm : (env "m")^2 = (4 : ℝ)⁻¹ := by
    have h := hc.1
    norm_num [halfTest, ConditionHolds, TermIsDefined, exprValue] at h ⊢
    exact h
  have he : env "e" ≠ 0 := by
    simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2
  refine ⟨2*(env "e")⁻¹, fun u => env "e"*(2*√(A u))⁻¹, ?_⟩
  filter_upwards [ht] with u hu
  have hD : PowerExtension.real.powDefined (A u) (env "m") ∧ (√(B u)) ≠ 0 := by
    have h := hu.1
    cases full <;> simp only [source, quadraticExpr, linear, v, z, add, mul, pow, inv, squareExpr, root, Bool.false_eq_true, ite_false, ite_true] at h <;>
      read_rule at h <;> exact ⟨h.1, by simpa [real_root_two, B] using h.2.2⟩
  have ha : 0 < A u := ((real_pow_defined_iff _ _).1 hD.1).resolve_right
    fun h => let ⟨k, hk⟩ := h.2; not_integer hm k hk
  have hb : 0 < B u := Real.sqrt_ne_zero'.1 hD.2
  have hA : HasStrictDerivAt A (env "e") u := by
    simpa [A] using (((hasStrictDerivAt_id u).const_mul (env "e")).const_add (env "d"))
  have hd : HasStrictDerivAt (fun y => √(A y)) (env "e"*(2*√(A u))⁻¹) u :=
    ((Real.hasStrictDerivAt_sqrt ha.ne').comp u hA).congr_deriv (by simp [div_eq_mul_inv, mul_comm])
  have hy : 0 < √(A u) := Real.sqrt_pos.2 ha
  have hn := mul_ne_zero he (inv_ne_zero (mul_ne_zero two_ne_zero hy.ne'))
  have hExp : PowerExtension.real.powDefined (√(A u)) (2*env "m"+1) :=
    (real_pow_defined_iff _ _).2 (.inl hy)
  have hAu : env "d"+env "e"*u = A u := rfl
  have hInv : (√(A u)^2 + -1 * env "d") * (env "e")⁻¹ = u := affine_inverse he ha
  have hEq := half_jacobian (G := B u) (m := env "m") ha he
  cases full <;> simp only [squareResidual, source, quadraticExpr, pullback, linear, v, z, add, mul, pow, inv, squareExpr, root, neg,
    Bool.false_eq_true, ite_false, ite_true] <;> read_rule
  all_goals
    simp only [real_root_two, real_root_defined_two, hAu, hInv, Bool.true_and,
      Bool.false_eq_true, false_and, false_or, he, true_and, and_true, not_false_eq_true]
    refine ⟨⟨ha.le, hd, hn⟩, ?_⟩
    repeat' apply And.intro
    all_goals first | exact hExp | simpa [B] using hb.le | simpa [B] using hD.2 | simpa [B, A, Toolkit.real_pow_eq] using hEq

private theorem stationaryChart_holds (r : CalculusRule) (full : Bool)
    (hx : r.x = "x") (hb : r.body = source full) :
    (stationaryChart r full).HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simp only [stationaryChart, CalculusRule.HoldsOffAllCuts, hx, hb]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide, by decide⟩ ?_
  intro env hc t _
  have he : env "e" = 0 := by
    simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc
  refine ⟨(env "d")^(env "m"), Eventually.of_forall fun u hu => ?_⟩
  cases full <;> simp only [source, quadraticExpr, linear, v, z, add, mul, pow, inv, squareExpr, root, Bool.false_eq_true, ite_false, ite_true] at * <;>
    read_rule at hu ⊢ <;> simp only [he, zero_mul, add_zero, Toolkit.real_pow_eq, and_true] at hu ⊢ <;>
    exact ⟨hu.2, hu.1⟩

private theorem intValue_two : intValue? (2 : ℝ) = some 2 :=
  (intValue?_eq_some_iff ..).2 (by norm_num)

private def witness (s : String) : ℝ := if s = "b" then 0 else if s = "m" then 1/2 else 1
private theorem near_one : ∀ᶠ u : ℝ in 𝓝 1, 0 < 1+u := by
  filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with u hu
  linarith

local macro "read_half_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, witness, written, halfTest, balance, discriminant, neg, mul, add, squareExpr, inv, pow, z, v,
    real_root_two, real_root_defined_two, FieldInterpretation.real, Expr.closed, Function.update])

/-- Keep all and only the mathematical selectors of the printed formula. -/
def rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution with
    id := rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:91"
    conditions := written true }

/-- The supplied discriminant or normalized discriminant is negative at a
regular point of the source. It makes the printed coordinate undefined. -/
theorem rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted_not_holds_real : ¬ rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_substitution_auxiliary_undefined (r := rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted) rfl witness 1
    ?_ ?_ ("I1", rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted.integrals[0]!.2) ?_ (rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted.substs[0]!.2) ?_ ?_
  · read_half_witness [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted]
  · filter_upwards [near_one] with u hu
    have hq : 0 < 1 + u^2 := by positivity
    have hr : √(1 + u^2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    read_half_witness [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution, hu, hu.ne', hq, hq.le, hr, intValue_two]
  · simp [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution]
  · rfl
  · read_half_witness [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution]

/-- A moving affine factor can itself be used as a square coordinate. -/
def rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot : CalculusRule := squareChart rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution true

/-- A stationary affine factor is a constant multiplier. -/
def rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionWithConstantWeight : CalculusRule := stationaryChart rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution true

theorem rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot_holds_real : rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot.HoldsForAllExponents .real :=
  half_affine_square_chart_holds rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution true rfl rfl rfl

theorem rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionWithConstantWeight_holds_real : rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionWithConstantWeight.HoldsForAllExponents .real :=
  stationaryChart_holds rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution true rfl rfl

/-- The stationary and moving charts keep the entire original real source. -/
theorem rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted [] [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionWithConstantWeight, rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_half_witness [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [near_one] with u hu
    have hq : 0 < 1 + u^2 := by positivity
    have hr : √(1 + u^2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    read_half_witness [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitution, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, hu, hu.ne', hq, hq.le, hr, intValue_two]
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionWithConstantWeight, by simp, ?_, ht.2⟩
      intro cond hcond
      simp only [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionWithConstantWeight, stationaryChart, List.mem_cons, List.not_mem_nil, or_false] at hcond
      subst cond
      exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩
    · refine ⟨rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot, by simp, ?_, ht.2⟩
      intro cond hcond
      simp only [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionByAffineSquareRoot, squareChart, List.mem_cons, List.not_mem_nil, or_false] at hcond
      rcases hcond with rfl | rfl
      · exact ht.1 halfTest (by simp [rubi01_02_01_02Version4_16Rule091LinearPowerOverSqrtQuadraticSubstitutionAsPrinted, written])
      · exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩

/-- Keep all and only the mathematical selectors of the printed formula. -/
def rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution with
    id := rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:92"
    conditions := written false }

/-- The supplied discriminant or normalized discriminant is negative at a
regular point of the source. It makes the printed coordinate undefined. -/
theorem rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted_not_holds_real : ¬ rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_substitution_auxiliary_undefined (r := rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted) rfl witness 1
    ?_ ?_ ("I1", rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted.integrals[0]!.2) ?_ (rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted.substs[0]!.2) ?_ ?_
  · read_half_witness [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted]
  · filter_upwards [near_one] with u hu
    have hq : 0 < 1 + u^2 := by positivity
    have hr : √(1 + u^2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    read_half_witness [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution, hu, hu.ne', hq, hq.le, hr, intValue_two]
  · simp [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution]
  · rfl
  · read_half_witness [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution]

/-- A moving affine factor can itself be used as a square coordinate. -/
def rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionByAffineSquareRoot : CalculusRule := squareChart rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution false

/-- A stationary affine factor is a constant multiplier. -/
def rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionWithConstantWeight : CalculusRule := stationaryChart rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution false

theorem rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionByAffineSquareRoot_holds_real : rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionByAffineSquareRoot.HoldsForAllExponents .real :=
  half_affine_square_chart_holds rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution false rfl rfl rfl

theorem rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionWithConstantWeight_holds_real : rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionWithConstantWeight.HoldsForAllExponents .real :=
  stationaryChart_holds rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution false rfl rfl

/-- The stationary and moving charts keep the entire original real source. -/
theorem rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted [] [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionWithConstantWeight, rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionByAffineSquareRoot] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_half_witness [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [near_one] with u hu
    have hq : 0 < 1 + u^2 := by positivity
    have hr : √(1 + u^2) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
    read_half_witness [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitution, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, hu, hu.ne', hq, hq.le, hr, intValue_two]
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionWithConstantWeight, by simp, ?_, ht.2⟩
      intro cond hcond
      simp only [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionWithConstantWeight, stationaryChart, List.mem_cons, List.not_mem_nil, or_false] at hcond
      subst cond
      exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩
    · refine ⟨rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionByAffineSquareRoot, by simp, ?_, ht.2⟩
      intro cond hcond
      simp only [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionByAffineSquareRoot, squareChart, List.mem_cons, List.not_mem_nil, or_false] at hcond
      rcases hcond with rfl | rfl
      · exact ht.1 halfTest (by simp [rubi01_02_01_02Version4_16Rule092LinearPowerOverSqrtQuadraticBinomialSubstitutionAsPrinted, written])
      · exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩

end OSR.Rubi
