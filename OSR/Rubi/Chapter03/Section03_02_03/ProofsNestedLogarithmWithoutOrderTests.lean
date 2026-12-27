module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_03.StatedRules001To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_02_03.ProofsRules002To013OfPowerOfLogOfPowerOfTwoLinearPowersByReduction
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads

@[expose] public noncomputable section

/-! # Descending a power of a logarithm of two affine powers

The order descends by an integer shift. Over the reals, the only parameter
in a written divisor is the slope `b` of the first affine base.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A real reduction with only the written divisor. -/
def rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor : CalculusRule :=
  { rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy with
    id := "integration.rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor"
    legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:2"
    description := "Descend a nested logarithm power with only the written divisor"
    conditions := [.ne (.var "b") (.int 0)] }

noncomputable def rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor.heads : List HeadSemantics := rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.heads

theorem rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor_holds_real :
    rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor.HoldsForAllExponentsWithHeads rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor.heads .real :=
  ⟨rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_real.1, fun E _ =>
    rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_of_divisor (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) _ fun env hc => by
      simpa [ConditionHolds, TermIsDefined, exprValue] using hc.1⟩

/-- No order constraint on the logarithm power in the moving complex chart. -/
def rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm : CalculusRule :=
  { rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy with
    id := "integration.rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm"
    legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:2"
    description := "Descend a nested logarithm power of any order on a moving chart"
    conditions := [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0),
      .ne (.var "p") (.int 0), .ne (.var "q") (.int 0), .ne (.var "r") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

noncomputable def rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.heads : List HeadSemantics := rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy.heads

theorem rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm_holds_complex :
    rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.HoldsForAllExponentsWithHeads rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
      rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_complex.1
      (fun E _ env hc t hF => by
        have hthin : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
            (PowerExtension.complexWithHeads E) "x" (.ne (.var "f") (.int 0) :: rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.conditions)
            rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.body rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.offCutComplex :=
          branchCutsAreThin_of_moves (by decide)
        have hf : env "f" ≠ 0 := by
          have hD := hF.self_of_nhds.1.1.2.2.2.resolve_left (by simp [Expr.closed])
          have hz := (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hD
          simpa only [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm,
            rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy, evalWithPowers,
            Function.update_of_ne (by decide : "f" ≠ "x")] using
            left_ne_zero_of_mul (left_ne_zero_of_mul hz)
        exact hthin env (fun c hm => (List.mem_cons.1 hm).elim
          (fun h => by subst c; simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hf)
          (hc c)) t hF)
      fun E _ => rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy_holds_of_divisor
        (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) _ fun env hc => by
          simpa [ConditionHolds, TermIsDefined, exprValue] using hc.1


/-- A negative fractional order with a constant logarithm. -/
def nestedLogOrderSample (s : String) : ℝ :=
  if s = "e" then Real.exp 1 else if s = "p" ∨ s = "q" ∨ s = "r" then 0
  else if s = "s" then -(1 / 2) else 1

theorem rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor_instance :
    (∀ c ∈ rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor.conditions, ConditionHoldsWithPowers .real .real nestedLogOrderSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update nestedLogOrderSample "x" x) rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor.body := by
  constructor
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, nestedLogOrderSample]
  · have h : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 0 by fun_prop) (Ioi_mem_nhds (by norm_num))
    filter_upwards [h] with x hx
    norm_num [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor, rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy,
      DefinedWithPowers, evalWithPowers, PowerExtension.real, FieldInterpretation.real, nestedLogOrderSample,
      Real.rpow_zero, Real.exp_pos, Real.log_exp, hx]

/-- Two affine bases have different zeros, and the logarithm has negative order. -/
def movingNestedLogSample (s : String) : ℂ :=
  if s = "c" then 2 else if s = "s" then -1 else 1

theorem rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.heads ∧
      (∀ c ∈ rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex movingNestedLogSample c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.varyingVariables (Function.update movingNestedLogSample "x" x) rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm.body := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm_holds_complex.1
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    simp [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, movingNestedLogSample]
  · have hA : ∀ᶠ x : ℂ in 𝓝 0, 1 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 1 + x) 0 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hC : ∀ᶠ x : ℂ in 𝓝 0, 2 + x ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => 2 + x) 0 by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hcont : ContinuousAt (fun x : ℂ => (1 + x) * (2 + x)) 0 := by fun_prop
    have hB : ∀ᶠ x : ℂ in 𝓝 0, (1 + x) * (2 + x) ∈ Complex.slitPlane :=
      hcont (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have hlog : Complex.log (2 : ℂ) ≠ 0 := by
      intro h
      have hz := Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)
      rw [h, Complex.exp_zero] at hz
      norm_num at hz
    have hL : ∀ᶠ x : ℂ in 𝓝 0, Complex.log ((1 + x) * (2 + x)) ≠ 0 := by
      have h : ContinuousAt (fun x : ℂ => Complex.log ((1 + x) * (2 + x))) 0 := (continuousAt_clog (by simp : (1 + (0 : ℂ)) * (2 + 0) ∈ Complex.slitPlane)).comp (f := fun x : ℂ => (1 + x) * (2 + x)) hcont
      exact h.eventually_ne (by simpa using hlog)
    filter_upwards [hA, hC, hB, hL] with x ha hc hb hl
    norm_num [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm, rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopy, movingNestedLogSample, HasValueOffCuts,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, Expr.closed,
      evalWithPowers, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PrincipalDomain.complex, Complex.cpow_one, ha, hc, hb, hl, Complex.slitPlane_ne_zero hb, intValue?_eq_some_iff]
    exact Or.inr ⟨-1, by norm_num⟩

/-- A real reduction with only the written divisor. -/
def rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor : CalculusRule :=
  { rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction with
    id := "integration.rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor"
    legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:7"
    description := "Descend a nested logarithm power with only the written divisor"
    conditions := [.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0)] }

noncomputable def rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor.heads : List HeadSemantics := rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.heads

theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor_holds_real :
    rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor.HoldsForAllExponentsWithHeads rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor.heads .real :=
  ⟨rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_real.1, fun E _ =>
    rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_of_divisor (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E) _ fun env hc => by
      simpa [ConditionHolds, TermIsDefined, exprValue] using hc.1⟩

/-- No order constraint on the logarithm power in the moving complex chart. -/
def rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm : CalculusRule :=
  { rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction with
    id := "integration.rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm"
    legacyId := some "rubi:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s:7"
    description := "Descend a nested logarithm power of any order on a moving chart"
    conditions := [.ne (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int 1))) (.int 0),
      .ne (.var "b") (.int 0), .ne (.var "d") (.int 0),
      .ne (.var "p") (.int 0), .ne (.var "q") (.int 0), .ne (.var "r") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

noncomputable def rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.heads : List HeadSemantics := rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction.heads

theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm_holds_complex :
    rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.HoldsForAllExponentsWithHeads rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.heads .complex :=
  .of_off_all_cuts (by decide) <|
    holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide)
      rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_complex.1
      (fun E _ env hc t hF => by
        have hthin : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
            (PowerExtension.complexWithHeads E) "x" (.ne (.var "f") (.int 0) :: rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.conditions)
            rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.body rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.offCutComplex :=
          branchCutsAreThin_of_moves (by decide)
        have hf : env "f" ≠ 0 := by
          have hD := hF.self_of_nhds.2.1.1.2.2.2.resolve_left (by simp [Expr.closed])
          have hz := (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ hD
          simpa only [rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm,
            rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction, evalWithPowers,
            Function.update_of_ne (by decide : "f" ≠ "x")] using
            left_ne_zero_of_mul (left_ne_zero_of_mul hz)
        exact hthin env (fun c hm => (List.mem_cons.1 hm).elim
          (fun h => by subst c; simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hf)
          (hc c)) t hF)
      fun E _ => rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReduction_holds_of_divisor
        (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E) _ fun env hc => by
          simpa [ConditionHolds, TermIsDefined, exprValue] using hc.1


/-- A negative fractional log order also works with a nonconstant weight. -/
theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor_instance :
    (∀ c ∈ rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor.conditions, ConditionHoldsWithPowers .real .real nestedLogOrderSample c) ∧
    ∀ᶠ x : ℝ in 𝓝 0, DefinedWithPowers .real .real (Function.update nestedLogOrderSample "x" x) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithWrittenDivisor.body := by
  constructor
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, nestedLogOrderSample]
  · filter_upwards [rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithWrittenDivisor_instance.2,
      Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with x hx hpos
    refine ⟨?_, hx⟩
    change -1 < x at hpos
    have hl : 0 < 1 + x := by linarith
    norm_num [DefinedWithPowers, evalWithPowers, PowerExtension.real, nestedLogOrderSample, hl]

/-- The complex sample works with a nonconstant affine weight as well. -/
theorem rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm_instance :
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.heads ∧
      (∀ c ∈ rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.conditions, ConditionHoldsWithPrincipalValues
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex movingNestedLogSample c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.varyingVariables (Function.update movingNestedLogSample "x" x) rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionWithMovingLogarithm.body := by
  obtain ⟨E, hE, hcond, hF⟩ := rubi03_02_03Rule002PowerOfLogOfPowerOfTwoLinearPowersReductionListCopyWithMovingLogarithm_instance
  refine ⟨E, hE, ?_, ?_⟩
  · intro c hc
    rcases List.mem_cons.1 hc with rfl | hm
    · norm_num [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, movingNestedLogSample]
    · exact hcond c hm
  · filter_upwards [hF] with x hx
    exact ⟨⟨⟨trivial, trivial, trivial⟩, trivial, hx.1.1.2.1.1.2.2.2⟩, hx⟩

end OSR.Rubi
