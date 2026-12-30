module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Proportional affine factors with different real signs -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

local notation "parentRule" => rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting

/-- The written selector only equates the cross products of the affine coefficients. -/
def rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting with
    id := rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.id ++ "AsPrinted"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)]
    offCutComplex := [] }

local notation "printedRule" => rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted

private noncomputable def witness : String → ℝ := fun k =>
  if k = "m" then 2⁻¹ else if k = "f" then -1 else
  if k = "b" ∨ k = "c" ∨ k = "e" ∨ k = "g" then 0 else 1

private noncomputable def movingWitness (k : String) : ℝ :=
  if k = "m" then 2⁻¹ else if k = "f" ∨ k = "g" then -1 else 1

/-- Near zero the first affine and the quadratic are positive. The second
affine is negative and its source order is integral, but the printed
coefficient uses it at order `1/2`. -/
theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := printedRule) rfl ?_ movingWitness 0 ?_ ?_ ?_
  · intro i hi
    rcases List.mem_singleton.mp hi with rfl
    rfl
  · real_defined [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting, movingWitness]
  · have hL : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t :=
      (show ContinuousAt (fun t : ℝ => 1 + t) 0 by fun_prop).eventually_const_lt (by norm_num)
    have hQ : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t + t^2 :=
      (show ContinuousAt (fun t : ℝ => 1 + t + t^2) 0 by fun_prop).eventually_const_lt (by norm_num)
    filter_upwards [hL, hQ] with t hL hQ
    have hN : -1 + -1*t ≠ 0 := by linarith
    real_defined [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting, movingWitness, hL, hQ, hN, hL.ne', hQ.ne']
    exact Or.inr ⟨by linarith, 1, by norm_num⟩
  · intro Φ hΦ
    have half_not_int : ¬ ∃ n : ℤ, (1/2 : ℝ) = n := by
      rintro ⟨n, hn⟩
      exact not_integer 1 2 (by decide) (by norm_num : ((2 : ℤ) : ℝ) * (1/2) = ((1 : ℤ) : ℝ)) n hn
    real_defined [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting, movingWitness, assignmentWithIntegralValues, intValue?_eq_some_iff, half_not_int] at hΦ

/-- If the scale is positive or its exponent integral, transfer the first power to
its proportional base. No positivity is assumed for a base raised to an integral order. -/
theorem real_merge_on_proportional_base {u v scale m n : ℝ}
    (hu : PowerExtension.real.powDefined u m) (hv : PowerExtension.real.powDefined v n)
    (hs : u = scale * v) (hscale : (∃ j : ℤ, m = j) ∨ 0 < scale) :
    PowerExtension.real.powDefined scale m ∧ PowerExtension.real.powDefined v (m+n) ∧
    PowerExtension.real.pow u m * PowerExtension.real.pow v n =
      PowerExtension.real.pow scale m * PowerExtension.real.pow v (m+n) := by
  obtain ⟨hm, hmul⟩ : PowerExtension.real.powDefined v m ∧
      PowerExtension.real.pow u m = PowerExtension.real.pow scale m * PowerExtension.real.pow v m := by
    by_cases hm : ∃ j : ℤ, m = j
    · obtain ⟨j, rfl⟩ := hm
      exact ⟨Or.inr ⟨InterpretationLaws.real.pow.ne_zero _ _ hv, j, rfl⟩,
        by simp [hs, real_pow_eq, Real.rpow_intCast, mul_zpow]⟩
    · have hs' := hscale.resolve_left hm
      have hu' := (real_pow_defined_iff _ _).mp hu |>.resolve_right (fun h => hm h.2)
      have hv' : 0 < v := pos_of_mul_pos_right (hs ▸ hu') hs'.le
      exact ⟨Or.inl hv', by simp [hs, real_pow_eq, Real.mul_rpow hs'.le hv'.le]⟩
  have hs₀ : scale ≠ 0 := fun h => InterpretationLaws.real.pow.ne_zero _ _ hu (by simp [hs, h])
  obtain ⟨hdef, hsum⟩ := InterpretationLaws.real.alg.add v m n hm hv
  exact ⟨hscale.elim (fun hj => .inr ⟨hs₀, hj⟩) Or.inl, hdef, by rw [hmul, hsum, mul_assoc]⟩

namespace WrittenProportionalAffinePowers

abbrev v := Expr.var
abbrev z := Expr.int
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev pw := Expr.pow
abbrev x := v "x"
abbrev d := v "d"
abbrev e := v "e"
abbrev f := v "f"
abbrev g := v "g"
abbrev m := v "m"
abbrev n := v "n"
abbrev firstAffine := add d (mul e x)
abbrev secondAffine := add f (mul g x)
abbrev quadratic := add (add (v "a") (mul (v "b") x)) (mul (v "c") (pw x (z 2)))
abbrev quadraticPower := pw quadratic (v "p")
abbrev det := add (mul e f) (mul (mul (z (-1)) d) g)
abbrev test := Condition.eq det (z 0)
abbrev inv (b : Expr) := pw b (z (-1))
abbrev scale (swap : Bool) := if swap then mul g (inv e) else mul e (inv g)
abbrev order (swap : Bool) := if swap then n else m
abbrev base (swap : Bool) := if swap then firstAffine else secondAffine
abbrev tests (swap : Bool) := [test,
  .ne (if swap then e else g) (z 0), .ne (if swap then g else e) (z 0),
  .or (.int (order swap)) (.gt (scale swap) (z 0))]
abbrev stationaryTests := [Condition.eq e (z 0), .eq g (z 0)]
abbrev movingResult (swap : Bool) := mul (pw (scale swap) (order swap)) (v "I1")
abbrev movingResidual (swap : Bool) := mul (pw (base swap) (add m n)) quadraticPower
abbrev stationaryResult := mul (mul (pw d m) (pw f n)) (v "I1")

private theorem affine_scale {d e f g : ℝ} (hg : g ≠ 0) (h : e*f=d*g) (t : ℝ) :
    d+e*t = (e*g⁻¹)*(f+g*t) := by
  field_simp
  linear_combination -h

local macro "read_affine" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [tests, stationaryTests, test, scale, order, base, movingResult, movingResidual,
    stationaryResult, d, e, f, g, m, n, firstAffine, secondAffine, quadraticPower, quadratic, v, z, pw, mul, add, x, inv, det,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed,
    Function.update, assignmentWithIntegrals, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Nat.reduceAdd, Bool.false_eq_true, ite_false, ite_true, dite_false, dite_true, Int.reduceLT, false_and, false_or, false_implies, String.reduceEq,
    true_and, and_true, IsEmpty.forall_iff, forall_const, Int.cast_zero, Int.cast_neg, Int.cast_one,
    zpow_neg_one, zpow_neg, zpow_one, neg_one_mul, real_lt_iff] $[$loc]?)

private theorem moving (swap : Bool) :
    ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" (tests swap)
      rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.body (movingResult swap) [("I1", movingResidual swap)] := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by cases swap <;> decide) fun env hc t ht => ?_
  have hd : env "e"*env "f" = env "d"*env "g" := by
    cases swap <;> (read_affine at hc; linear_combination hc.1)
  simp only [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at ht ⊢
  cases swap <;> read_affine at hc ht ⊢
  · obtain ⟨hk, hp, he⟩ := real_merge_on_proportional_base ht.1.1 ht.1.2
      (affine_scale hc.2.1 hd t) (hc.2.2.2.imp id And.right)
    exact ⟨⟨Or.inr hp, ht.2⟩, ⟨hc.2.1, hk⟩, by rw [← mul_assoc, ← he]⟩
  · obtain ⟨hk, hp, he⟩ := real_merge_on_proportional_base ht.1.2 ht.1.1
      (affine_scale hc.2.1 (by linear_combination -hd) t) (hc.2.2.2.imp id And.right)
    rw [add_comm (env "n") (env "m")] at hp he
    exact ⟨⟨Or.inr hp, ht.2⟩, ⟨hc.2.1, hk⟩, by rw [← mul_assoc, ← he, mul_comm (PowerExtension.real.pow _ (env "n"))]⟩

private theorem stationary :
    ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" stationaryTests
      rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.body stationaryResult [("I1", quadraticPower)] := by
  refine InterpretationLaws.real.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  read_affine at hc
  obtain ⟨he, hg⟩ := hc
  simp only [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at ht ⊢
  read_affine at ht ⊢
  simp only [he, hg, zero_mul, add_zero] at ht ⊢
  exact ⟨ht.2, ht.1, trivial⟩

end WrittenProportionalAffinePowers

open WrittenProportionalAffinePowers

/-- Combine into the first affine power when the second phase can be transferred. -/
def rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingByFirstAffinePower : CalculusRule :=
  { parentRule with
    id := rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.id ++ "ByFirstAffinePower"
    conditions := tests true
    result := movingResult true
    integrals := [("I1", movingResidual true)]
    offCutComplex := [] }

/-- Combine into the second affine power when the first phase can be transferred. -/
def rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingBySecondAffinePower : CalculusRule :=
  { parentRule with
    id := rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.id ++ "BySecondAffinePower"
    conditions := tests false
    result := movingResult false
    integrals := [("I1", movingResidual false)]
    offCutComplex := [] }

/-- Both affine factors are constant, so extract them without a slope divisor. -/
def rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAtStationaryAffines : CalculusRule :=
  { parentRule with
    id := rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting.id ++ "AtStationaryAffines"
    conditions := stationaryTests
    result := stationaryResult
    integrals := [("I1", quadraticPower)]
    offCutComplex := [] }

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingByFirstAffinePower_holds_real :
    rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingByFirstAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (moving true)

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingBySecondAffinePower_holds_real :
    rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingBySecondAffinePower.HoldsForAllExponents .real := .of_off_all_cuts_real (moving false)

theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAtStationaryAffines_holds_real :
    rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAtStationaryAffines.HoldsForAllExponents .real := .of_off_all_cuts_real stationary

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, PowerExtension.realWithHeads,
    FieldInterpretation.withHeadInterpretation, tests, stationaryTests, test, scale, order, det, firstAffine, secondAffine, quadraticPower, quadratic,
    d, e, f, g, m, n, x, add, mul, pw, v, z, inv, intValue?_eq_some_iff, Function.update] $[$loc]?)

/-- At a regular source point one orientation admits the transferred order, unless both slopes vanish. -/
theorem rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted []
      [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingByFirstAffinePower, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingBySecondAffinePower, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAtStationaryAffines] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted, witness]
  · apply Eventually.of_forall
    intro t
    read_chart [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting, witness]
    exact ⟨1, by norm_num⟩
  · intro E _ env t ht
    have hdet : env "e" * env "f" = env "d" * env "g" := by
      have hc := ht.1 test (by simp [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted, test, det, v, z, add, mul, d, e, f, g])
      read_chart [test] at hc
      linear_combination hc
    have hsrc := ht.2.self_of_nhds
    read_chart [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAsPrinted, rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewriting] at hsrc
    have hu : PowerExtension.real.powDefined (env "d"+env "e"*t) (env "m") := hsrc.1.1
    have hv : PowerExtension.real.powDefined (env "f"+env "g"*t) (env "n") := hsrc.1.2
    have hu0 := InterpretationLaws.real.pow.ne_zero _ _ hu
    have hv0 := InterpretationLaws.real.pow.ne_zero _ _ hv
    by_cases hg : env "g" = 0
    · have he : env "e" = 0 := by
        have hf : env "f" ≠ 0 := by simpa [hg] using hv0
        exact (mul_eq_zero.mp (by simpa [hg] using hdet)).resolve_right hf
      refine ⟨rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAtStationaryAffines, by simp, ?_, ht.2⟩
      read_chart [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingAtStationaryAffines, he, hg]
    · have he : env "e" ≠ 0 := by
        intro he
        have hd : env "d" ≠ 0 := by simpa [he] using hu0
        exact (mul_ne_zero hd hg) (by simpa [he] using hdet.symm)
      have hscale := affine_scale hg hdet t
      by_cases hs : (∃ j : ℤ, env "m" = j) ∨ 0 < env "e" * (env "g")⁻¹
      · refine ⟨rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingBySecondAffinePower, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingBySecondAffinePower, hdet, he, hg, hs]
        simpa [FieldInterpretation.real, intValue?_eq_some_iff, Real.rpow_neg_one, zpow_neg_one] using hs
      · have hm : ¬ ∃ j : ℤ, env "m" = j := fun h => hs (.inl h)
        have hu' := (real_pow_defined_iff _ _).mp hu |>.resolve_right (fun h => hm h.2)
        have hk : env "e" * (env "g")⁻¹ < 0 :=
          lt_of_le_of_ne (le_of_not_gt (fun h => hs (.inr h))) (mul_ne_zero he (inv_ne_zero hg))
        have hv' : env "f" + env "g"*t < 0 := by
          have hp' : 0 < (env "e"*(env "g")⁻¹)*(env "f"+env "g"*t) := hscale ▸ hu'
          by_contra! hv'
          exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hk.le hv')) hp'
        have hn := ((real_pow_defined_iff _ _).mp hv |>.resolve_left (not_lt_of_ge hv'.le)).2
        refine ⟨rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingByFirstAffinePower, by simp, ?_, ht.2⟩
        read_chart [rubi01_02_01_03Rule003TwoLinearPowersTimesQuadraticPowerRewritingByFirstAffinePower, hdet, he, hg, hn]
        exact Or.inl (by simpa [FieldInterpretation.real, intValue?_eq_some_iff] using hn)

end OSR.Rubi
