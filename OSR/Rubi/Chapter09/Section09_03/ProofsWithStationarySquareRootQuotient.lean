module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.StationaryRootQuotient
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! In the proportional case, the written square-root quotient is locally constant. Move the
outer weight in front of the integral without changing the source or choosing a square-root sign. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- For proportional radicands the written weight multiplies the primitive of the unweighted inverse. -/
def rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient : CalculusRule :=
  { rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution with
    id := rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.id ++ "AtStationaryQuotient"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.3 Miscellaneous integration rules.m:1"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.var "I1")
    integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))]
    substs := []
    conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "g")))) (.int 0)] }

def rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.heads : List HeadSemantics := []

private theorem stationary_1_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.conditions
      rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.body rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.result rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution] at hc ht hF ⊢
  read_rule at hc ht hF ⊢
  simp only [L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left', neg_lt_zero, zero_lt_one, true_implies] at ht hF ⊢
  have he := L.eventually_const_of_proportional_affine_root_quotient
    (by simpa only [neg_mul, one_mul] using hc : env "e" * env "f" + -(env "d" * env "g") = 0)
    (hF.mono fun v hv => by
      exact ⟨hv.1.1.1.1, hv.1.1.1.2.1, L.pow.ne_zero_of_ne_zero_or_powDefined_neg_one hv.1.1.1.2.2⟩)
  let ψ (v : 𝕜) : 𝕜 := P.pow (env "a" + env "b" * (fun u => I.ext.fn "F" [u])
    (env "c" * I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹)) (env "n")
  have hψ : HasDerivAt ψ 0 t := by
    refine (hasDerivAt_const t (ψ t)).congr_of_eventuallyEq ?_
    filter_upwards [he] with v hv
    simp only [ψ, mul_assoc, hv]
  refine ⟨fun _ => 0, ψ, 0, ?_, hasDerivAt_const _ _, hψ, ?_, ?_, ?_⟩
  · intro v z
    simp [ψ]
  · exact ht.2
  · exact ht.1
  · simp [ψ]

theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient_holds_real :
    rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.HoldsForAllExponentsWithHeads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.heads .real := ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.heads], fun E _ => stationary_1_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient_holds_complex :
    rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.HoldsForAllExponentsWithHeads rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.heads .complex := .of_off_all_cuts (by decide) <| ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule001PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.heads], fun E _ => stationary_1_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- For proportional radicands the written weight multiplies the primitive of the unweighted inverse. -/
def rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient : CalculusRule :=
  { rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution with
    id := rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution.id ++ "AtStationaryQuotient"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.3 Miscellaneous integration rules.m:2"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.fn "F" (.args [(.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))])))) (.var "n")) (.var "I1")
    integrals := [("I1", (.pow (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))]
    substs := []
    conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "g")))) (.int 0)] }

def rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.heads : List HeadSemantics := []

private theorem stationary_2_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.conditions
      rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.body rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.result rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitution] at hc ht hF ⊢
  read_rule at hc ht hF ⊢
  simp only [L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left', neg_lt_zero, zero_lt_one, true_implies] at ht hF ⊢
  have he := L.eventually_const_of_proportional_affine_root_quotient
    (by simpa only [neg_mul, one_mul] using hc : env "e" * env "f" + -(env "d" * env "g") = 0)
    (hF.mono fun v hv => by
      exact ⟨hv.1.1.1.1, hv.1.1.1.2.1, L.pow.ne_zero_of_ne_zero_or_powDefined_neg_one hv.1.1.1.2.2⟩)
  let ψ (v : 𝕜) : 𝕜 := P.pow (env "a" + env "b" * (fun u => I.ext.fn "F" [u])
    (env "c" * I.root (env "d" + env "e" * v) 2 * (I.root (env "f" + env "g" * v) 2)⁻¹)) (env "n")
  have hψ : HasDerivAt ψ 0 t := by
    refine (hasDerivAt_const t (ψ t)).congr_of_eventuallyEq ?_
    filter_upwards [he] with v hv
    simp only [ψ, mul_assoc, hv]
  refine ⟨fun _ => 0, ψ, 0, ?_, hasDerivAt_const _ _, hψ, ?_, ?_, ?_⟩
  · intro v z
    simp [ψ]
  · exact ht.2
  · exact ht.1
  · simp [ψ]

theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient_holds_real :
    rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.HoldsForAllExponentsWithHeads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.heads .real := ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.heads], fun E _ => stationary_2_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient_holds_complex :
    rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.HoldsForAllExponentsWithHeads rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.heads .complex := .of_off_all_cuts (by decide) <| ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule002PowerOfLinearInFunctionOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticBinomialSubstitutionAtStationaryQuotient.heads], fun E _ => stationary_2_of_laws (InterpretationLaws.complexWithHeads E)⟩

end OSR.Rubi
