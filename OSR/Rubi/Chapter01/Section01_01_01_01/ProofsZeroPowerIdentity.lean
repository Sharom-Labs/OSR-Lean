module

public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.ZeroPowerIdentity

@[expose] public section

/-! # The closed form at exponent zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

noncomputable def zeroAffinePowerSample : String → ℝ
  | "m" | "p" => 0
  | "b" => 3
  | _ => 1

/-- At `m = 0` the integrand is one wherever the original power is defined. -/
def rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower : CalculusRule :=
  { rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution with
    id := "integration.rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower"
    shape := .antideriv
    conditions := [.eq (.var "m") (.int 0)]
    result := .var "x"
    integrals := []
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Closed form at zero power order" }

noncomputable def rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower.heads : List HeadSemantics := []

theorem rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower_holds_real :
    rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower.HoldsForAllExponentsWithHeads rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.realWithHeads E) (by decide)

theorem rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower_holds_complex :
    rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower.HoldsForAllExponentsWithHeads rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.complexWithHeads E) (by decide)

theorem rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower_instance :
    ZeroPowerRealPoint rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution zeroAffinePowerSample 1 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  all_goals try (solve | zero_power_real_values [rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower, rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution, zeroAffinePowerSample])
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
  change 0 < x at hx
  zero_power_real_values [rubi01_01_01_01Version4_16Rule005LinearPowerSubstitutionZeroPower, rubi01_01_01_01Version4_16Rule005LinearPowerSubstitution, zeroAffinePowerSample]
  exact Or.inl (by positivity)

end OSR.Rubi
