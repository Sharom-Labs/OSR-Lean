module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsOfWrittenEllipticFormsAtNegativeScale
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Eliminate one square root by a real change of variable -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the first square root as the coordinate, without introducing an elliptic amplitude. -/
def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate : CalculusRule :=
  {rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted with
    id := rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.id ++ "BySquareRootCoordinate"
    shape := .antiderivSubst
    result := .app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "b") (.int (-1))) (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app2 .mul (.pow (.var "b") (.int (-1))) (.pow (.var "x") (.int 2))))) (.int 2))) (.int (-1)))]
    substs := [("I1", .app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real :
    rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate.HoldsForAllExponents .real := by
  have L := InterpretationLaws.real
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [real_root_two, real_root_defined_two] at hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  refine ⟨2 * b⁻¹, fun v => (2 * Real.sqrt (b * v))⁻¹ * b, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨⟨⟨hp, hq⟩, hr⟩, hz⟩ := hv
  have hpos : 0 < b * v := lt_of_le_of_ne hp fun h => hz (by simp [← h])
  have hroot : Real.sqrt (b * v) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hd := (Real.hasStrictDerivAt_sqrt hpos.ne').comp v (((hasStrictDerivAt_id v).const_mul b))
  have hx : b⁻¹ * ((Real.sqrt (b * v)) ^ 2) = v := by
    rw [show ((Real.sqrt (b * v)) ^ 2) = b * v by rw [Real.sq_sqrt hpos.le]]
    exact inv_mul_cancel_left₀ hc v
  have hder : (2 * Real.sqrt (b * v))⁻¹ * b ≠ 0 := by
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hroot)) hc
  simp only [hx, hc, not_false_eq_true, true_and]
  refine ⟨⟨hp, ?_, hder⟩, ⟨⟨hq, hr⟩, ?_⟩, ?_⟩
  · simpa [Function.comp_def] using hd
  · intro h
    exact hz (by rw [mul_assoc, h, mul_zero])
  · have hqr : Real.sqrt (c + d * v) * Real.sqrt (e + f * v) ≠ 0 := fun h =>
      hz (by rw [mul_assoc, h, mul_zero])
    rw [mul_assoc]
    field_simp [hc, hroot, hqr]

/-- Use the first square root as the coordinate, without introducing an elliptic amplitude. -/
def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted with
    id := rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.id ++ "BySquareRootCoordinate"
    shape := .antiderivSubst
    result := .app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "b") (.int (-1))) (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app2 .mul (.pow (.var "b") (.int (-1))) (.pow (.var "x") (.int 2))))) (.int 2))) (.int (-1)))]
    substs := [("I1", .app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real :
    rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real

/-- Use the first square root as the coordinate, without introducing an elliptic amplitude. -/
def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate : CalculusRule :=
  {rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted with
    id := rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.id ++ "BySquareRootCoordinate"
    shape := .antiderivSubst
    result := .app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "b") (.int (-1))) (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app2 .mul (.pow (.var "b") (.int (-1))) (.pow (.var "x") (.int 2))))) (.int 2))) (.int (-1)))]
    substs := [("I1", .app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real :
    rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real

/-- Use the first square root as the coordinate, without introducing an elliptic amplitude. -/
def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormAsPrinted with
    id := rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedForm.id ++ "BySquareRootCoordinate"
    shape := .antiderivSubst
    result := .app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "b") (.int (-1))) (.pow (.var "x") (.int 2))))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app2 .mul (.pow (.var "b") (.int (-1))) (.pow (.var "x") (.int 2))))) (.int 2))) (.int (-1)))]
    substs := [("I1", .app2 .root (.app2 .mul (.var "b") (.var "x")) (.int 2))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real :
    rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real

/-- Use the first square root as the coordinate, without introducing an elliptic amplitude. -/
def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormBySquareRootCoordinate : CalculusRule :=
  {rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted with
    id := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm.id ++ "BySquareRootCoordinate"
    shape := .antiderivSubst
    result := .app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "b") (.int (-1))) (.app2 .add (.pow (.var "x") (.int 2)) (.app2 .mul (.int (-1)) (.var "a")))))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app2 .mul (.pow (.var "b") (.int (-1))) (.app2 .add (.pow (.var "x") (.int 2)) (.app2 .mul (.int (-1)) (.var "a")))))) (.int 2))) (.int (-1)))]
    substs := [("I1", .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real :
    rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormBySquareRootCoordinate.HoldsForAllExponents .real := by
  have L := InterpretationLaws.real
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormBySquareRootCoordinate, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormAsPrinted, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [real_root_two, real_root_defined_two] at hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a at hc hF ⊢
  refine ⟨2 * b⁻¹, fun v => (2 * Real.sqrt (a + b * v))⁻¹ * b, ?_⟩
  filter_upwards [hF] with v hv
  obtain ⟨⟨⟨hp, hq⟩, hr⟩, hz⟩ := hv
  have hpos : 0 < a + b * v := lt_of_le_of_ne hp fun h => hz (by simp [← h])
  have hroot : Real.sqrt (a + b * v) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hd := (Real.hasStrictDerivAt_sqrt hpos.ne').comp v (((hasStrictDerivAt_id v).const_mul b |>.const_add a))
  have hx : b⁻¹ * ((Real.sqrt (a + b * v)) ^ 2 + -1 * a) = v := by
    rw [show ((Real.sqrt (a + b * v)) ^ 2 + -1 * a) = b * v by rw [Real.sq_sqrt hpos.le]; ring]
    exact inv_mul_cancel_left₀ hc v
  have hder : (2 * Real.sqrt (a + b * v))⁻¹ * b ≠ 0 := by
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hroot)) hc
  simp only [hx, hc, not_false_eq_true, true_and]
  refine ⟨⟨hp, ?_, hder⟩, ⟨⟨hq, hr⟩, ?_⟩, ?_⟩
  · simpa [Function.comp_def] using hd
  · intro h
    exact hz (by rw [mul_assoc, h, mul_zero])
  · have hqr : Real.sqrt (c + d * v) * Real.sqrt (e + f * v) ≠ 0 := fun h =>
      hz (by rw [mul_assoc, h, mul_zero])
    rw [mul_assoc]
    field_simp [hc, hroot, hqr]

/-- Use the first square root as the coordinate, without introducing an elliptic amplitude. -/
def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormBySquareRootCoordinate : CalculusRule :=
  {rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormAsPrinted with
    id := rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedForm.id ++ "BySquareRootCoordinate"
    shape := .antiderivSubst
    result := .app2 .mul (.app2 .mul (.int 2) (.pow (.var "b") (.int (-1)))) (.var "I1")
    integrals := [("I1", .pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "b") (.int (-1))) (.app2 .add (.pow (.var "x") (.int 2)) (.app2 .mul (.int (-1)) (.var "a")))))) (.int 2)) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.app2 .mul (.pow (.var "b") (.int (-1))) (.app2 .add (.pow (.var "x") (.int 2)) (.app2 .mul (.int (-1)) (.var "a")))))) (.int 2))) (.int (-1)))]
    substs := [("I1", .app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int 2))]
    conditions := [.ne (.var "b") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real :
    rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormBySquareRootCoordinate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormBySquareRootCoordinate_holds_real

end OSR.Rubi
