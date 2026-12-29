module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.StationaryRootQuotient
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! In the proportional case, the written square-root quotient is locally constant. Move the
outer weight in front of the integral without changing the source or choosing a square-root sign. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- For proportional radicands the written weight multiplies the primitive of the unweighted inverse. -/
def rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient : CalculusRule :=
  { rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution with
    id := rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution.id ++ "AtStationaryQuotient"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:108"
    shape := .antiderivRec
    result := .app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.app2 .mul (.var "c") (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2))) (.pow (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2)) (.int (-1))))))) (.var "n")) (.var "I1")
    integrals := [("I1", (.pow (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2)))) (.int (-1))))]
    substs := []
    conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f"))
      (.app2 .mul (.int (-1)) (.app2 .mul (.var "d") (.var "g")))) (.int 0)] }

private theorem stationary_108_of_laws
    {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.conditions
      rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.body rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.result rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient, rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitution] at hc ht hF ⊢
  read_rule at hc ht hF ⊢

  have he := L.eventually_const_of_proportional_affine_root_quotient
    (by simpa only [neg_mul, one_mul] using hc : env "e" * env "f" + -(env "d" * env "g") = 0)
    (hF.mono fun v hv => by
      tauto)
  let ψ (v : 𝕜) : 𝕜 := P.pow (env "a" + env "b" * (fun u => P.pow (env "F") u)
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

theorem rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient_holds_real :
    rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.HoldsForAllExponents .real := stationary_108_of_laws InterpretationLaws.real

theorem rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient_holds_complex :
    rubi02_03Rule108PowerOfLinearInExpOfQuotientOfSqrtLinearBySqrtLinearOverQuadraticSubstitutionAtStationaryQuotient.HoldsForAllExponents .complex := holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <| stationary_108_of_laws InterpretationLaws.complex

end OSR.Rubi
