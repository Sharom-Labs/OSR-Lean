module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules002To018
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.DepressedCubicFactors
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Real factors of the depressed cubic in §1.3.1 #5 and #16

Take the powers of the absolute values of the two factors. The original
exponent is nonintegral, so the real source already requires a positive
cubic. No point cut or sign restriction on either single factor is needed. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The weighted rule and its unweighted counterpart have the same cubic. -/
def depressedCubicRule (weighted : Bool) : CalculusRule :=
  if weighted then rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting else rubi01_03_01Rule005CubicPowerRewriting

def depressedCubicExpr (x : Expr) : Expr :=
  .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") x)) (.app2 .mul (.var "d") (.pow x (.int 3)))

def depressedCubicRootGuard : Condition := .eq (depressedCubicExpr (.var "r")) (.int 0)

def depressedCubicLeft : Expr := .app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "r"))

def depressedCubicRight : Expr :=
  let x := Expr.var "x"; let r := Expr.var "r"
  .app2 .add (.var "b") (.app2 .mul (.var "d")
    (.app2 .add (.app2 .add (.pow x (.int 2)) (.app2 .mul r x)) (.pow r (.int 2))))

def depressedCubicWeighted (weighted : Bool) (h : Expr) : Expr :=
  if weighted then .app2 .mul (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")) h else h

def depressedCubicRealIntegrand (weighted : Bool) : Expr :=
  let F := fun b => Expr.pow (.app2 .root (.pow b (.int 2)) (.int 2)) (.var "p")
  depressedCubicWeighted weighted (.app2 .mul (F depressedCubicLeft) (F depressedCubicRight))

def depressedCubicRealRule (weighted : Bool) : CalculusRule :=
  let r := depressedCubicRule weighted
  { r with id := r.id ++ "RealRootFactors"
           result := .var "I1"
           independent := r.independent ++ ["r"]
           conditions := r.conditions ++ [depressedCubicRootGuard]
           integrals := [("I1", depressedCubicRealIntegrand weighted)] }

def rubi01_03_01Rule005CubicPowerRewritingRealRootFactors : CalculusRule := depressedCubicRealRule false

def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingRealRootFactors : CalculusRule := depressedCubicRealRule true

private theorem depressed_root_real (v : String → ℝ) :
    ConditionHoldsWithPowers .real PowerExtension.real v depressedCubicRootGuard ↔
      v "a" + v "b" * v "r" + v "d" * v "r" ^ 3 = 0 := by
  have h3 : ∃ n : ℤ, (3 : ℝ) = ↑n ∧ (n < 0 → v "r" ≠ 0) := ⟨3, by norm_num, by norm_num⟩
  norm_num [depressedCubicRootGuard, depressedCubicExpr, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, h3]

private theorem depressed_cubic_read_real (v : String → ℝ) (x : ℝ)
    (hn : ¬ ∃ k : ℤ, v "p" = k)
    (hr : v "a" + v "b" * v "r" + v "d" * v "r" ^ 3 = 0) (weighted : Bool)
    (hF : DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) (depressedCubicRule weighted).body) :
    DefinedWithPowers .real PowerExtension.real (Function.update v "x" x) (depressedCubicRealIntegrand weighted) ∧
      evalWithPowers .real PowerExtension.real (Function.update v "x" x) (depressedCubicRealIntegrand weighted) =
        evalWithPowers .real PowerExtension.real (Function.update v "x" x) (depressedCubicRule weighted).body := by
  let L := x - v "r"
  let Q := v "b" + v "d" * (x ^ 2 + v "r" * x + v "r" ^ 2)
  let P := v "a" + v "b" * x + v "d" * x ^ 3
  have hprod : L * Q = P := depressed_cubic_factor hr x
  have h3 : ∃ n : ℤ, (3 : ℝ) = ↑n ∧ (n < 0 → x ≠ 0) := ⟨3, by norm_num, by norm_num⟩
  have powDom : (0 < P ∨ P ≠ 0 ∧ ∃ k : ℤ, v "p" = k) := by
    cases weighted <;> simp [depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
      rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, h3, P] at hF ⊢
    all_goals first | exact hF.2.2 | exact hF.2
  have hP : 0 < P := powDom.resolve_right (fun h => hn h.2)
  have hnL : 0 < |L| := abs_pos.2 (mul_ne_zero_iff.mp (hprod ▸ hP.ne')).1
  have hnQ : 0 < |Q| := abs_pos.2 (mul_ne_zero_iff.mp (hprod ▸ hP.ne')).2
  have hv : |L| ^ v "p" * |Q| ^ v "p" = P ^ v "p" := by
    rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, hprod, abs_of_pos hP]
  have h2 (y : ℝ) : ∃ n : ℤ, (2 : ℝ) = ↑n ∧ (n < 0 → y ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  have con (y : ℝ) : 0 ≤ y ^ 2 := sq_nonneg y
  simp only [L, Q, P] at hnL hnQ hv
  cases weighted <;> simp [depressedCubicRealIntegrand, depressedCubicWeighted, depressedCubicLeft,
    depressedCubicRight, depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, intValue_real_two, Real.rpow_two, Real.rpow_natCast,
    h2, Real.sqrt_sq_eq_abs, con, ← sub_eq_add_neg, hnL, hnQ, hv] at hF ⊢
  exact hF.1

private theorem depressed_cubic_holds_real (weighted : Bool) :
    (depressedCubicRealRule weighted).HoldsOffAllCuts .real := by
  suffices ReductionHoldsForAllExponents .real PowerExtension.real "x" (depressedCubicRealRule weighted).conditions
    (depressedCubicRule weighted).body (.var "I1") [("I1", depressedCubicRealIntegrand weighted)] by
    cases weighted <;> exact this
  intro v hc t hF
  have hRoot := (depressed_root_real v).1 (hc _ (List.mem_append_right _ (by simp)))
  have hN : ¬ ∃ j : ℤ, v "p" = j := by
    have hp := hc (.nint (.var "p")) (List.mem_append_left _ (by cases weighted <;> simp [depressedCubicRule,
      rubi01_03_01Rule005CubicPowerRewriting, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting]))
    rintro ⟨j, hj⟩
    exact hp.2 ⟨j, (FieldInterpretation.real.toInt?_eq _ _).2 hj⟩
  have hH := hF.mono fun x hx => depressed_cubic_read_real v x hN hRoot weighted hx
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · rcases List.mem_singleton.1 hi with rfl
    exact hH.mono fun _ hx => hx.1
  · have H := hΦ ("I1", depressedCubicRealIntegrand weighted) (List.mem_cons_self ..)
    rw [hH.self_of_nhds.2] at H
    simpa [assignmentWithIntegralValues, evalWithPowers] using H

theorem rubi01_03_01Rule005CubicPowerRewritingRealRootFactors_holds_real :
    rubi01_03_01Rule005CubicPowerRewritingRealRootFactors.HoldsForAllExponents .real := depressed_cubic_holds_real false

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingRealRootFactors_holds_real :
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingRealRootFactors.HoldsForAllExponents .real := depressed_cubic_holds_real true

def depressedCubicSample {K : Type*} [Field K] (name : String) : K :=
  if name = "a" then 6 else if name = "b" then -7 else if name = "p" then 3 / 2 else
    if name = "r" then 2 else if name = "s" then -1 else 1

private theorem depressed_sample_conds_real (weighted : Bool) :
    ∀ c ∈ (depressedCubicRule weighted).conditions,
      ConditionHoldsWithPowers .real PowerExtension.real depressedCubicSample c := by
  have h2 (y : ℝ) : ∃ n : ℤ, (2 : ℝ) = n ∧ (n < 0 → y ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  have h3 (y : ℝ) : ∃ n : ℤ, (3 : ℝ) = n ∧ (n < 0 → y ≠ 0) := ⟨3, by norm_num, by norm_num⟩
  cases weighted <;> norm_num [depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real, depressedCubicSample, h2, h3,
    Real.rpow_natCast, intValue_real_three_halves_eq_none]

private theorem depressed_sample_body_real (weighted : Bool) :
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers .real PowerExtension.real
      (Function.update depressedCubicSample "x" x) (depressedCubicRule weighted).body := by
  have hC : Continuous (fun x : ℝ => 6 + -7 * x + x ^ 3) := by fun_prop
  have hL : Continuous (fun x : ℝ => 1 + x) := by fun_prop
  have hP : ∀ᶠ x : ℝ in 𝓝 0, 0 < 6 + -7 * x + x ^ 3 := hC.continuousAt (lt_mem_nhds (by norm_num))
  have hV : ∀ᶠ x : ℝ in 𝓝 0, 0 < 1 + x := hL.continuousAt (lt_mem_nhds (by norm_num))
  filter_upwards [hP, hV] with x hx hy
  cases weighted <;> norm_num [depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, depressedCubicSample, Real.rpow_natCast,
    intValue_real_three, hx, hy]
  all_goals exact .inl (by simpa only [neg_mul] using hx)

private theorem depressed_real_applies (weighted : Bool) :
    ∃ v : String → ℝ,
      (∀ c ∈ (depressedCubicRealRule weighted).conditions, ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers .real PowerExtension.real
        (Function.update v "x" x) (depressedCubicRealRule weighted).body := by
  refine ⟨depressedCubicSample, ?_, depressed_sample_body_real weighted⟩
  intro c hc
  rcases List.mem_append.1 hc with h | h
  · exact depressed_sample_conds_real weighted c h
  · rcases List.mem_singleton.1 h with rfl
    apply (depressed_root_real _).2
    norm_num [depressedCubicSample]

theorem rubi01_03_01Rule005CubicPowerRewritingRealRootFactors_applies_real :
    ∃ v : String → ℝ,
      (∀ c ∈ rubi01_03_01Rule005CubicPowerRewritingRealRootFactors.conditions,
        ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers .real PowerExtension.real
        (Function.update v "x" x) rubi01_03_01Rule005CubicPowerRewritingRealRootFactors.body := depressed_real_applies false

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingRealRootFactors_applies_real :
    ∃ v : String → ℝ,
      (∀ c ∈ rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingRealRootFactors.conditions,
        ConditionHoldsWithPowers .real PowerExtension.real v c) ∧
      ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers .real PowerExtension.real
        (Function.update v "x" x) rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingRealRootFactors.body := depressed_real_applies true

private theorem depressed_sample_refutes_real (weighted : Bool) :
    ¬ (depressedCubicRule weighted).HoldsOffAllCuts .real := by
  cases weighted
  all_goals
    apply not_reductionHoldsForAllExponents_of_result_not_defined depressedCubicSample 0
      (depressed_sample_conds_real _) (depressed_sample_body_real _)
    intro Φ h
    simp only [depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
      rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting] at h
    norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, depressedCubicSample,
      Real.rpow_natCast, intValue_real_two, intValue_real_three, assignmentWithIntegralValues] at h

/-- With `(a,b,d)=(6,-7,1)`, the source at zero has positive base `6`, but Cardano's discriminant is `-400`. -/
theorem rubi01_03_01Rule005CubicPowerRewriting_not_holds_real :
    ¬ rubi01_03_01Rule005CubicPowerRewriting.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| depressed_sample_refutes_real false

/-- The same bad discriminant with the regular weight `1+x`. -/
theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting_not_holds_real :
    ¬ rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| depressed_sample_refutes_real true

end OSR.Rubi
