module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.MonomialRadicalParts
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Reduction of a monomial over a quadratic radical -/

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Lower the monomial order using the entire quadratic radical. -/
def rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical : CalculusRule :=
  let s := .app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2))
  let kernel := .pow (.app2 .root s (.int 2)) (.int (-1))
  let p := .var "n"
  let m := .var "m"
  { rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction with
    id := "integration.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical"
    conditions := [.ne (.app2 .mul (.var "e") m) (.int 0)]
    result := monomialRadicalPartsResult .arcsinh p
    integrals := [("I1", .app2 .mul (.app2 .mul (monomialWeight (.app2 .sub m (.int 1))) quadraticRadical)
      (.app2 .mul (.pow (affineInverseAngle .arcsinh) (.app2 .sub p (.int 1))) kernel)),
      ("I2", .app2 .mul (.app2 .mul (monomialWeight (.app2 .sub m (.int 2))) (.pow (affineInverseAngle .arcsinh) p))
        (.pow quadraticRadical (.int (-1))))]
    description := "Lower the monomial order without factoring the quadratic radical" }

private theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.conditions rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.body
      rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.result rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical, rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction, monomialRadicalPartsResult,
    monomialWeight, quadraticRadical, affineInverseAngle, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "m" = m, env "n" = p at *
  obtain ⟨⟨hM, hA, hP⟩, hR, hRInv⟩ := hF
  have hd1 := hM.mono fun _ h => K.defined_sub_one h
  have hd2 := hM.mono fun _ h => K.defined_of_eq_add_int (-2) (q := m - 2) h (by push_cast; ring)
  have hPd := hP.mono fun _ h => K.defined_sub_one h
  have hr := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hA
    (fun x => by ring)
  have hrd := hr.1
  have hk := hr.2.mono fun x h => (Or.inl h : _ ∨ P.powDefined (I.root (1 + (c * x) ^ 2) 2) (-1))
  have hD := ic.hasDerivAt_arcsinh (r := 1 + (c * t) ^ 2) hA.self_of_nhds (by ring)
  refine ⟨by tauto, fun F h1 h2 => ⟨by tauto, ?_⟩⟩
  have hW := ((hD.comp t ((hasDerivAt_id' t).const_mul c)).const_mul b).const_add a
  have hPder := K.hasDerivAt_comp (f := fun x => a + b * I.fn .arcsinh (c * x)) hP.self_of_nhds hW
  simp only [← mul_inv_rev]
  refine monomial_radical_parts K ic (mul_ne_zero hcs.1 hcs.2) hM.self_of_nhds hR.self_of_nhds
    (K.ne_zero_of_ne_zero_or_powDefined_neg_one hRInv.self_of_nhds) ?_ h1 h2
  simpa only [mul_one, mul_assoc, mul_comm, mul_left_comm] using hPder

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_real :
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.HoldsForAllExponents .real :=
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_complex :
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Lower the monomial order using the entire quadratic radical. -/
def rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical : CalculusRule :=
  { rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical with
    id := "integration.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical"
    legacyId := rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.legacyId }

private theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical_holds_of_laws [CharZero 𝕜]
    (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical.conditions rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical.body
      rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical.result rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical.integrals :=
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionWithUnfactoredRadical_holds_of_laws K ic

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical_holds_real :
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical.HoldsForAllExponents .real :=
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical_holds_of_laws PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical_holds_complex :
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyWithUnfactoredRadical_holds_of_laws PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
