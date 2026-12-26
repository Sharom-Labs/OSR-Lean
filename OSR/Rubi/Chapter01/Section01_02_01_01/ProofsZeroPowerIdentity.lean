module

public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules007To012AndUnreleasedRule015
public import OSR.Toolkit.ZeroPowerIdentity

@[expose] public section

/-! # The closed form at exponent zero -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

noncomputable def zeroQuadraticPowerSample : String → ℝ
  | "m" | "p" => 0
  | "b" => 3
  | _ => 1

/-- At `p = 0` the integrand is one wherever the original power is defined. -/
def rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower : CalculusRule :=
  { rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients with
    id := "integration.rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower"
    shape := .antideriv
    conditions := [.eq (.var "p") (.int 0)]
    result := .var "x"
    integrals := []
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Closed form at zero power order" }

noncomputable def rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower.heads : List HeadSemantics := []

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower_holds_real :
    rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.realWithHeads E) (by decide)

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower_holds_complex :
    rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.complexWithHeads E) (by decide)

theorem rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower_instance :
    ZeroPowerRealPoint rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients zeroQuadraticPowerSample 1 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  all_goals try (solve | zero_power_real_values [rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, zeroQuadraticPowerSample])
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
  change 0 < x at hx
  zero_power_real_values [rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficientsZeroPower, rubi01_02_01_01Rule012QuadraticPowerRewritingAnyCoefficients, zeroQuadraticPowerSample]
  exact Or.inl (by positivity)

/-- At `p = 0` the integrand is one wherever the original power is defined. -/
def rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower : CalculusRule :=
  { rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution with
    id := "integration.rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower"
    shape := .antideriv
    conditions := [.eq (.var "p") (.int 0)]
    result := .var "x"
    integrals := []
    substs := []
    offCutReal := []
    offCutComplex := []
    description := "Closed form at zero power order" }

noncomputable def rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower.heads : List HeadSemantics := []

theorem rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower_holds_real :
    rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.realWithHeads E) (by decide)

theorem rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower_holds_complex :
    rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower.heads], fun E _ => ?_⟩
  exact zero_power_identity (InterpretationLaws.complexWithHeads E) (by decide)

theorem rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower_instance :
    ZeroPowerRealPoint rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution zeroQuadraticPowerSample 1 := by
  intro E
  refine ⟨?_, ?_, ?_⟩
  all_goals try (solve | zero_power_real_values [rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower, rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution, zeroQuadraticPowerSample])
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
  change 0 < x at hx
  zero_power_real_values [rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitutionZeroPower, rubi01_02_01_01Rule025PowerOfQuadraticInLinearSubstitution, zeroQuadraticPowerSample]
  exact Or.inl (by positivity)

end OSR.Rubi
