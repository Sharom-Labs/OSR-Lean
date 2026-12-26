module

public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.ZeroPowerIdentity
import OSR.Toolkit.ZeroPowerFactor

@[expose] public section

/-! # Integrands with a factor at order zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

noncomputable def zeroFactorSample060708 : String → ℝ
  | "m" | "b" => 0
  | "e" => 2
  | _ => 1

/-- At `m = 0`, omit the zero-order factor, preserving all other factors. -/
def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor : CalculusRule :=
  { rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting with
    id := "integration.rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor"
    shape := .antiderivRec
    conditions := [.eq (.var "m") (.int 0)]
    result := .var "I1"
    integrals := [("I1", (.pow (.app1 .coth (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.var "x")))))) (.var "p")))]
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Integrate the weight without the zero-order factor" }

noncomputable def rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor.heads : List HeadSemantics := []

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor_holds_real :
    rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor.HoldsForAllExponentsWithHeads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting (InterpretationLaws.realWithHeads E)

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor_holds_complex :
    rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor.HoldsForAllExponentsWithHeads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor.heads], fun E _ => ?_⟩
  zero_power_factor_reduce rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting (InterpretationLaws.complexWithHeads E)

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor_instance :
  ZeroPowerRealPoint rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting zeroFactorSample060708 1 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  · zero_power_real_values [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, zeroFactorSample060708]
  · filter_upwards [(Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))] with x hx
    change 0 < x at hx
    zero_power_real_values [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, zeroFactorSample060708]
    have hs : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr (by norm_num)
    have hc : RealFunctions.coth 1 ≠ 0 := by
      rw [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh]
      exact one_div_ne_zero (div_ne_zero hs.ne' (Real.cosh_pos 1).ne')
    zero_power_real_values [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, zeroFactorSample060708]
    exact ⟨Or.inl (by positivity), hx, Or.inr ⟨hc, 1, by norm_num⟩⟩
  · zero_power_real_values [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewritingZeroPowerFactor, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, zeroFactorSample060708]

end OSR.Rubi
