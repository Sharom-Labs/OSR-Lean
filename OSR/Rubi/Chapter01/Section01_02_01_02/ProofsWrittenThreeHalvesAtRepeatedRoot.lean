module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SubstitutionDomain
public import OSR.Toolkit.AffineQuadraticReciprocals
import OSR.FractionalPower.QuadraticToolkit

@[expose] public section

/-! # Written three-halves reduction at its repeated root -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul

/-- Retain the written result, the common-root condition, and the positive integral order. -/
def rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten : CalculusRule :=
  { rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction with
    id := rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.id ++ "AsWritten"
    conditions := [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.conditions.head!,
      .int (.var "m"), .gt (.var "m") (.int 0),
      .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0)] }

private def sample {K : Type} [Field K] (k : String) : K := if k = "b" then 2 else 1

private theorem real_source : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + 2 * v + v^2 ∧ 0 < 1 + v :=
  ((show ContinuousAt (fun v : ℝ => 1 + 2*v + v^2) 0 by fun_prop).eventually
    (lt_mem_nhds (by norm_num))).and
  ((show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop).eventually
    (lt_mem_nhds (by norm_num)))

private theorem complex_source : ∀ᶠ v : ℂ in 𝓝 0, 1 + 2 * v + v^2 ∈ Complex.slitPlane ∧ 1 + v ≠ 0 :=
  ((show ContinuousAt (fun v : ℂ => 1 + 2*v + v^2) 0 by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp))).and
  ((show ContinuousAt (fun v : ℂ => 1 + v) 0 by fun_prop).eventually_ne (by simp))

local macro "read_real" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, sample, CoverageReading.real, PowerExtension.realWithHeads,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.real,
    intValue?_eq_some_iff, List.head!, $hs,*])

local macro "read_complex" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, sample, CoverageReading.complex, PowerExtension.complexWithHeads,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, 
    PowerExtension.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, PrincipalDomain.complex,
    evalWithPowers, Complex.cpow_natCast, Complex.cpow_neg_one, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Function.update, intValue?_eq_some_iff, List.head!, $hs,*])

/-- The At `m = 1` the repeated root gives the constant shift a negative order. -/
theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten_not_holds_real : ¬ rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample 0 ?_ ?_
    r.integrals.head! (List.mem_cons_self ..) ?_
  · read_real [r]
  · filter_upwards [real_source] with v ⟨hq, hl⟩
    read_real [r, hq, hq.ne', hl.ne', hl]
  · read_real [r]

/-- The same repeated-root witness has a regular complex source. -/
theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten_not_holds_complex : ¬ rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl sample 0 ?_ ?_
    r.integrals.head! (List.mem_cons_self ..) ?_
  · read_complex [r]
  · filter_upwards [complex_source] with v ⟨hq, hl⟩
    read_complex [r, hq, Complex.slitPlane_ne_zero hq, hl]
    exact Or.inr ⟨1, by simp⟩
  · read_complex [r]

/-! At a repeated root, extract the locally constant ratio `L³/Q^(3/2)`.
Leaving the affine power `L^(m-3)` as the residual avoids any order pole. -/

open OSR.Toolkit.AffineQuadraticReciprocals (line quad v i)

local notation "Lₑ" => line (v "d") (v "e")
local notation "Qₑ" => quad (v "b")
local notation "Qhalf" => Expr.pow Qₑ (i 3 *ₑ Expr.pow (i 2) (i (-1)))

/-- At a repeated common root, use a single affine-power residual. -/
def rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot : CalculusRule :=
  { rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction with
    id := rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.id ++ "AtRepeatedRoot"
    conditions := [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction.conditions.head!,
      .eq (v "b" *ₑ v "e" +ₑ i (-2) *ₑ v "c" *ₑ v "d") (i 0), .ne (v "e") (i 0)]
    result := (.pow Lₑ (i 3) *ₑ .pow Qhalf (i (-1))) *ₑ v "I1"
    integrals := [("I1", .pow Lₑ (v "m" +ₑ i (-3)))] }

private theorem repeated_root_factor_deriv {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (A : InterpretationLaws I P)
    {a b c d e t : K} (he : e ≠ 0) (hD : d+e*t ≠ 0)
    (hroot : c*d^2 - b*d*e + a*e^2 = 0) (hshift : b*e - 2*c*d = 0)
    (hQ : P.powDefined (a+b*t+c*t^2) (3 * (2 : K)⁻¹)) :
    HasDerivAt (fun u => (d+e*u)^3 * (P.pow (a+b*u+c*u^2) (3 * (2 : K)⁻¹))⁻¹) 0 t := by
  have hq := A.pow.ne_zero _ _ hQ
  have hqp := A.pow_ne hQ
  have hW : (d+e*t)*(b+2*c*t) = 2*e*(a+b*t+c*t^2) := by
    apply (mul_right_cancel₀ he : _)
    linear_combination -2*hroot + -(d+e*t)*hshift
  have hq' := A.pow.hasDerivAt_comp_div (f := fun u => a+b*u+c*u^2) hQ
    (hasDerivAt_trinomial a b c t)
  refine (((hasDerivAt_line d e t).pow 3).mul (hq'.inv hqp)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, Pi.pow_apply, Pi.inv_apply]
  have heq : (b + 2*c*t) / (a+b*t+c*t^2) = 2*e / (d+e*t) :=
    (div_eq_div_iff hq hD).2 (by linear_combination hW)
  rw [mul_div_assoc, heq]
  generalize d+e*t = D at hD ⊢
  generalize P.pow (a+b*t+c*t^2) (3 * (2 : K)⁻¹) = U at hqp ⊢
  field_simp
  ring

private theorem repeated_root_sound {K : Type} [RCLike K] {I : FieldInterpretation K}
    {P : PowerExtension I} (A : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.conditions
      rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.body rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.result rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.integrals := by
  refine A.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
  have h := hF.self_of_nhds
  simp only [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.head!, line, quad,
    OSR.Toolkit.AffineQuadraticReciprocals.sq, OSR.Toolkit.AffineQuadraticReciprocals.add,
    OSR.Toolkit.AffineQuadraticReciprocals.mul, v, i] at hc h ⊢
  read_rule at hc h ⊢
  simp only [neg_one_mul, ← sub_eq_add_neg] at hc h ⊢
  obtain ⟨hr, hs, he⟩ := hc
  obtain ⟨hd, hq, hqp⟩ := h
  have hd0 := A.pow.ne_zero _ _ hd
  have hQ := hq.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hs' : env "b" * env "e" - 2 * env "c" * env "d" = 0 := by linear_combination hs
  refine ⟨A.pow.defined_of_eq_add_int (-3) hd (by push_cast; ring),
    ⟨hq, hqp⟩, repeated_root_factor_deriv A he hd0 ?_ hs' hQ, ?_⟩
  · linear_combination hr
  · rw [A.pow.pow_eq_pow_mul_zpow (-3) hd0 (by push_cast; ring)]
    simp only [zpow_neg, Int.reduceNeg]
    field_simp

/-- The repeated-root chart has no divisor that depends on the order. -/
theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot_holds_real :
    rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (repeated_root_sound InterpretationLaws.real)

theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot_holds_complex :
    rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (repeated_root_sound InterpretationLaws.complex)

/-- The shift either vanishes at the common root or the original guarded formula applies. -/
theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten []
      [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction] .real := by
  refine ⟨by simp, ?_, ⟨.none, sample, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_real []
  · filter_upwards [real_source] with v ⟨hq, hl⟩
    read_real [hq, hq.ne', hl.ne', hl]
  · intro E _ env t h
    rcases eq_or_ne (env "b" * env "e" + (-2) * env "c" * env "d") 0 with hz | hn
    · refine ⟨rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot, by simp, ?_, h.2⟩
      intro g hg
      simp only [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
        rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.head!, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.head!])
      · simpa only [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
          evalWithPowers, FieldInterpretation.withHeadInterpretation, Int.cast_neg, Int.cast_ofNat,
          Int.cast_zero, true_and] using hz
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten])
    · refine ⟨rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, by simp, ?_, h.2⟩
      intro g hg
      simp only [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.head!])
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten])
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten])
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten])
      · simpa only [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers,
          evalWithPowers, FieldInterpretation.withHeadInterpretation, Int.cast_neg, Int.cast_ofNat,
          Int.cast_zero, true_and] using hn

/-- The shift either vanishes at the common root or the original guarded formula applies. -/
theorem rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten []
      [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction] .complex := by
  refine ⟨by simp, ?_, ⟨.none, sample, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex []
  · filter_upwards [complex_source] with v ⟨hq, hl⟩
    read_complex [hq, Complex.slitPlane_ne_zero hq, hl]
    exact Or.inr ⟨1, by simp⟩
  · intro E _ env t h
    rcases eq_or_ne (env "b" * env "e" + (-2) * env "c" * env "d") 0 with hz | hn
    · refine ⟨rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot, by simp, ?_, h.2⟩
      intro g hg
      simp only [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAtRepeatedRoot,
        rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.head!, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.head!])
      · simpa only [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
          evalWithPowers, FieldInterpretation.withHeadInterpretation, Int.cast_neg, Int.cast_ofNat,
          Int.cast_zero, true_and] using hz
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten])
    · refine ⟨rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, by simp, ?_, h.2⟩
      intro g hg
      simp only [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten, rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReduction, List.head!])
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten])
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten])
      · exact h.1 _ (by simp [rubi01_02_01_02Rule028LinearPowerOverQuadraticToThreeHalvesReductionAsWritten])
      · simpa only [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
          evalWithPowers, FieldInterpretation.withHeadInterpretation, Int.cast_neg, Int.cast_ofNat,
          Int.cast_zero, true_and] using hn

end OSR.Rubi
