module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The printed partial fractions, requiring their coefficient square root to be defined and nonzero. -/
def rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut : CalculusRule :=
  let r := Expr.app2 .add (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.pow (.var "e") (.int (-1))))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))
  { rubi01_02_03_03Rule025BinomialOverTrinomialExpansion with
    id := rubi01_02_03_03Rule025BinomialOverTrinomialExpansion.id ++ "OffRootCut"
    conditions := .ne (.app2 .root r (.int 2)) (.int 0) :: rubi01_02_03_03Rule025BinomialOverTrinomialExpansion.conditions }

/-- Instance: `a = c = e = 1`, `d = b = -1`, `n = 2`, `n2 = 4`, at `x = 1`. -/
theorem rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut_holds_off_all_cuts :
    rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut.HoldsOffAllCuts .complex := by
  refine InterpretationLaws.complex.reduction_holds (derivative% rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule025BinomialOverTrinomialExpansionOffRootCut, rubi01_02_03_03Rule025BinomialOverTrinomialExpansion] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [IsDifferentiableTerm, assignmentWithIntegrals, String.reduceEq, ite_false, ite_true] at ⊢
  read_rule
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "n2" = n2 at *
  obtain ⟨⟨⟨⟨he, hc⟩, hd⟩, hr⟩, rfl, _, ha, ⟨k, hk⟩, _⟩ := hc
  have p (j : ℤ) (q : ℂ) (hq : q = n * 2⁻¹ * j) : PowerExtension.complex.pow x q = (x ^ k) ^ j := by
    rw [hq, hk, ← Int.cast_mul, PowerExtension.complex_pow_int, zpow_mul]
  have p1 := p 2 n (by push_cast; ring)
  have p2 := p 4 (2 * n) (by push_cast; ring)
  have py := p 1 (n * 2⁻¹) (by simp)
  have hD : PowerExtension.complex.powDefined x (n * 2⁻¹) := by
    rw [hk]
    exact InterpretationLaws.complex.pow.int_defined x k (InterpretationLaws.complex.pow.ne_zero x n hF.1)
  have r2 := InterpretationLaws.complex.root_sq _ hd
  obtain ⟨hx, -, hN⟩ := hF
  rw [p1, p2] at hN
  rw [p1, p2, py]
  simp only [zpow_one]
  generalize FieldInterpretation.complex.root (-2 * d * e⁻¹ + -1 * b * c⁻¹) 2 = r at *
  generalize x ^ k = y at *
  have eq : a + b * y ^ (2 : ℤ) + c * y ^ (4 : ℤ) =
      c * ((d * e⁻¹ + r * y + -1 * y ^ (2 : ℤ)) * (d * e⁻¹ + -1 * r * y + -1 * y ^ (2 : ℤ))) := by
    have ea : a = c * (d * e⁻¹) ^ 2 := by
      field_simp
      linear_combination -ha
    have eb : b = -c * r ^ 2 - 2 * c * (d * e⁻¹) := by
      rw [r2]
      field_simp
      ring
    rw [ea, eb]
    simp only [zpow_ofNat]
    ring
  rw [eq] at hN
  have hu := left_ne_zero_of_mul (right_ne_zero_of_mul hN)
  have hw := right_ne_zero_of_mul (right_ne_zero_of_mul hN)
  have cr : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc) hr
  refine ⟨by tauto, by tauto, ?_⟩
  rw [eq]
  have ed : d = e * (d * e⁻¹) := by field_simp
  have : d + e * y ^ (2 : ℤ) = e * (d * e⁻¹ + y ^ (2 : ℤ)) := by rw [mul_add, ← ed]
  rw [this]
  simp only [zpow_ofNat] at *
  generalize d * e⁻¹ = D at *
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at hu hw ⊢
  field_simp
  ring

end OSR.Rubi
