module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.MonomialRadicalParts
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Reduction of a monomial over a quadratic radical -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Lower the monomial order using the entire quadratic radical. -/
def rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical : CalculusRule :=
  let kernel := .pow (.app2 .sub (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))) (.int (-1))
  let p := .var "p"
  let m := .var "m"
  { rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction with
    id := "integration.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical"
    conditions := [.ne (.app2 .mul (.var "e") m) (.int 0)]
    result := monomialRadicalPartsResult .arctanh p
    integrals := [("I1", .app2 .mul (.app2 .mul (monomialWeight (.app2 .sub m (.int 1))) quadraticRadical)
      (.app2 .mul (.pow (affineInverseAngle .arctanh) (.app2 .sub p (.int 1))) kernel)),
      ("I2", .app2 .mul (.app2 .mul (monomialWeight (.app2 .sub m (.int 2))) (.pow (affineInverseAngle .arctanh) p))
        (.pow quadraticRadical (.int (-1))))]
    description := "Lower the monomial order without factoring the quadratic radical" }

private theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.conditions rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.body
      rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.result rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical, rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReduction, monomialRadicalPartsResult,
    monomialWeight, quadraticRadical, affineInverseAngle, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "p" = p at *
  obtain ⟨⟨hM, hA, hP⟩, hR, hRInv⟩ := hF
  have hd1 := hM.mono fun _ h => K.defined_sub_one h
  have hd2 := hM.mono fun _ h => K.defined_of_eq_add_int (-2) (q := m - 2) h (by push_cast; ring)
  have hPd := hP.mono fun _ h => K.defined_sub_one h
  have hk := hA.mono fun x h => (Or.inl (ic.arctanh_ne _ h) : _ ∨ P.powDefined (1 - (c * x) ^ 2) (-1))
  have hD := ic.arctanh _ hA.self_of_nhds
  refine ⟨by tauto, fun F h1 h2 => ⟨by tauto, ?_⟩⟩
  have hW := ((hD.comp t ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
  have hPder := K.hasDerivAt_comp (f := fun x => a + b * I.fn .arctanh (c * x)) hP.self_of_nhds hW
  simp only [← mul_inv_rev]
  refine monomial_radical_parts K ic (mul_ne_zero hcs.1 hcs.2) hM.self_of_nhds hR.self_of_nhds
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one hRInv.self_of_nhds) ?_ h1 h2
  simpa only [mul_one, mul_assoc, mul_comm, mul_left_comm] using hPder

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_real :
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.HoldsForAllExponents .real :=
  rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_complex :
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Lower the monomial order using the entire quadratic radical. -/
def rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical : CalculusRule :=
  { rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical with
    id := "integration.rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical"
    legacyId := rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01.legacyId }

private theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical.conditions rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical.body
      rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical.result rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical.integrals :=
  rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_of_laws K ic

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical_holds_real :
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical.HoldsForAllExponents .real :=
  rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical_holds_complex :
    rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_04Rule089XPowerTimesPowerOfLinearInArctanhOverSqrtQuadraticBinomialReductionCopyFrom07_03_01WithUnfactoredRadical_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
