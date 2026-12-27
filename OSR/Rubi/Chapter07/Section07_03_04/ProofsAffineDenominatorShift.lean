module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To012WithPowersOfLinearInArccothOrArctanh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.Toolkit

/-! # Algebraic monomial shifts before integration -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Split the denominator against a monomial of one lower order. -/
def rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope : CalculusRule :=
  { rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansion with
    id := "integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope"
    conditions := [.ne (.var "e") (.int 0)]
    description := "Lower the monomial order by splitting the affine denominator" }

private theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope.conditions
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope.body rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope.result
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope.HoldsForAllExponents .real :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Split the denominator against a monomial of one lower order. -/
def rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope : CalculusRule :=
  { rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01 with
    result := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope.result
    id := "integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope"
    conditions := [.ne (.var "e") (.int 0)]
    description := "Lower the monomial order by splitting the affine denominator" }

private theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope.conditions
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope.body rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope.result
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope.integrals :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope_holds_of_laws I P K

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope.HoldsForAllExponents .real :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01WithNonzeroAffineSlope_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Split the denominator against a monomial of one lower order. -/
def rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope : CalculusRule :=
  { rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy with
    result := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope.result
    id := "integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope"
    conditions := [.ne (.var "e") (.int 0)]
    description := "Lower the monomial order by splitting the affine denominator" }

private theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope.conditions
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope.body rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope.result
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope.integrals :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionWithNonzeroAffineSlope_holds_of_laws I P K

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope.HoldsForAllExponents .real :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyWithNonzeroAffineSlope_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
