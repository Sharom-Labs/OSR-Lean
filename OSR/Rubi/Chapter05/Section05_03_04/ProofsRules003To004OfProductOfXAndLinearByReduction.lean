module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules001To012WithPowersOfLinearInArccotOrArctan
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules003To010AndUnreleasedRules150To151OfXPowerAndLinearPowerByParts
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules127To161OfLinearInLogOfQuadraticBinomialByReduction
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: the arctangent over `x (d + e x)`, over ℝ with the logarithm of an absolute value -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ln|2 - 2/(1 + e x/d)|` for `ln(2 - 2/(1 + e x/d))`. -/
def rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReductionRealForm : CalculusRule := {rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction with
  id := rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]}

/-- The heads `rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReductionRealForm` uses. -/
def rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReductionRealForm.heads rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReductionRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  have A := ArctanDerivativeLaws.real_with_heads E
  refine L.one_integral_reduction_holds (n := "I1") fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReductionRealForm, rubi05_03_04Rule003PowerOfLinearInArctanOverProductOfXAndLinearReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨d0, e0⟩ := hc
  obtain ⟨⟨hA, hP⟩, h1⟩ := ht
  have t0 := left_ne_zero_of_mul h1
  have u0 := right_ne_zero_of_mul h1
  have hw := Section05_03_04.hasDerivAt_const_mul_id (env "c") t
  have g4 := (Section05_03_04.hasDerivAt_arctan_mul_expanded A hA).1
  have e1 : (1 + (env "c" * t) ^ 2)⁻¹ * env "c" = env "c" * (1 + env "c" ^ 2 * t ^ 2)⁻¹ := by
    rw [mul_pow]
    ring
  obtain ⟨g1, -, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  rw [e1] at g3
  obtain ⟨k1, k2, k3, k4⟩ := Section05_03_04.hasDerivAt_two_sub_two_div_one_add d0 u0 t0 e0
  have k5 : 2 + -2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ≠ 0 := fun h => by
    rw [h, inv_zero, zero_mul] at k4
    exact mul_ne_zero d0 (inv_ne_zero h1) k4.symm
  have hl := (IsLogarithmOn.real_ln_abs E).comp k3 k5
  rw [k4] at hl
  have sW := (ln_defined_abs_real E _).2 k5
  have aW := abs_defined_real E (2 + -2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)
  have m2 : (-1 : ℝ) * 2 = -2 := by norm_num
  simp only [mul_one, m2]
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => rfl, (g3.fun_mul hl).mul_const (env "d")⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

/-- `ln|2 - 2/(1 + e x/d)|` for `ln(2 - 2/(1 + e x/d))`. -/
def rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReductionRealForm : CalculusRule := {rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction with
  id := rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int (-1)))))]}

/-- The heads `rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReductionRealForm` uses. -/
def rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReductionRealForm.heads rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReductionRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  have A := ArctanDerivativeLaws.real_with_heads E
  refine L.one_integral_reduction_holds (n := "I1") fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReductionRealForm, rubi05_03_04Rule004PowerOfLinearInArccotOverProductOfXAndLinearReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨d0, e0⟩ := hc
  obtain ⟨⟨⟨q0, hA⟩, hP⟩, h1⟩ := ht
  have t0 := left_ne_zero_of_mul h1
  have u0 := right_ne_zero_of_mul h1
  have hw := (Section05_03_04.hasDerivAt_const_mul_id (env "c") t).fun_inv q0
  have g4 := (Section05_03_04.hasDerivAt_arctan_mul_inv_expanded A q0 hA).1
  have e1 : (1 + (env "c" * t)⁻¹ ^ 2)⁻¹ * (-env "c" / (env "c" * t) ^ 2) = -env "c" * (1 + env "c" ^ 2 * t ^ 2)⁻¹ :=
    ((A.arctan _ hA).comp t hw).unique (Section05_03_04.hasDerivAt_arctan_mul_inv_expanded A q0 hA).2
  obtain ⟨g1, -, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  rw [e1] at g3
  obtain ⟨k1, k2, k3, k4⟩ := Section05_03_04.hasDerivAt_two_sub_two_div_one_add d0 u0 t0 e0
  have k5 : 2 + -2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ≠ 0 := fun h => by
    rw [h, inv_zero, zero_mul] at k4
    exact mul_ne_zero d0 (inv_ne_zero h1) k4.symm
  have hl := (IsLogarithmOn.real_ln_abs E).comp k3 k5
  rw [k4] at hl
  have sW := (ln_defined_abs_real E _).2 k5
  have aW := abs_defined_real E (2 + -2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)
  have m2 : (-1 : ℝ) * 2 = -2 := by norm_num
  simp only [mul_one, m2]
  refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => rfl, (g3.fun_mul hl).mul_const (env "d")⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  field_simp
  ring

end OSR.Rubi
