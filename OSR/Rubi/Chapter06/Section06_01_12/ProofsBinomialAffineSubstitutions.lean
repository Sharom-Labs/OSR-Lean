module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Affine substitution for binomial hyperbolic arguments -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- Substitute the affine argument without splitting a power. -/
def rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor : CalculusRule := { rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitution with
  id := "integration.rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor"
  conditions := [.ne (.var "u1") (.int 0)] }

/-- Substitute the affine argument without splitting a power. -/
def rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor : CalculusRule := { rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitution with
  id := "integration.rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor"
  conditions := [.ne (.var "u1") (.int 0)] }

private theorem unweighted_affine_substitutions {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    (SubstitutionHoldsForAllExponents I P "x" rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.conditions
      rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.body rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.result rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.integrals rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.substs) ∧
    (SubstitutionHoldsForAllExponents I P "x" rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.conditions
      rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.body rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.result rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.integrals rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.substs) := by
  constructor <;>
  · refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc => ?_
    have hd : env "u1" ≠ 0 := by
      simpa [evalWithPowers] using (hc (.ne (.var "u1") (.int 0)) (by simp [rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor, rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor])).2.2
    refine ⟨(env "u1")⁻¹, fun x => env "u0" + env "u1" * x, fun x hF => ?_⟩
    have hD (env' : String → 𝕜) (he : AssignmentsAgreeExceptAt env env' "x" "I1") : env' "u1" = env "u1" :=
      he "u1" (by decide) (by decide)
    simp [rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor, rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor, rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitution, rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitution, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hD, one_mul] at hF ⊢
    refine ⟨?_, hF, env "u1", ?_, hd, ?_⟩
    · intro env' he _
      exact by rw [hD env' he]; exact ⟨.inl hd, rfl⟩
    · change HasStrictDerivAt (fun y : 𝕜 => env "u1" * y) (env "u1") x
      simpa only [id_eq, mul_one] using (hasStrictDerivAt_id x).const_mul (env "u1")
    · field_simp

/-- Substitute the affine argument without splitting a power. -/
def rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor : CalculusRule := { rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution with
  id := "integration.rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor"
  conditions := [.ne (.var "u1") (.int 0)]
  result := .app2 .mul (.pow (.var "u1") (.int (-1))) (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))] }

/-- Substitute the affine argument without splitting a power. -/
def rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor : CalculusRule := { rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution with
  id := "integration.rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor"
  conditions := [.ne (.var "u1") (.int 0)]
  result := .app2 .mul (.pow (.var "u1") (.int (-1))) (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .add (.var "x") (.app2 .mul (.int (-1)) (.var "u0"))) (.pow (.var "u1") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p"))))] }

private theorem weighted_affine_substitutions {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    (SubstitutionHoldsForAllExponents I P "x" rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.conditions
      rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.body rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.result rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.integrals rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.substs) ∧
    (SubstitutionHoldsForAllExponents I P "x" rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.conditions
      rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.body rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.result rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.integrals rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.substs) := by
  constructor <;>
  · refine substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env hc => ?_
    have hd : env "u1" ≠ 0 := by
      simpa [evalWithPowers] using (hc (.ne (.var "u1") (.int 0)) (by simp [rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor, rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor])).2.2
    refine ⟨(env "u1")⁻¹, fun x => env "u0" + env "u1" * x, fun x hF => ?_⟩
    have hD (env' : String → 𝕜) (he : AssignmentsAgreeExceptAt env env' "x" "I1") : env' "u1" = env "u1" :=
      he "u1" (by decide) (by decide)
    simp [rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor, rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor, rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitution, rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitution, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hD, one_mul] at hF ⊢
    rw [show (env "u1" * x) * (env "u1")⁻¹ = x by field_simp]
    refine ⟨?_, ⟨⟨.inl hd, hF.1⟩, hF.2⟩, env "u1", ?_, hd, ?_⟩
    · intro env' he _
      exact by rw [hD env' he]; exact ⟨.inl hd, rfl⟩
    · change HasStrictDerivAt (fun y : 𝕜 => env "u1" * y) (env "u1") x
      simpa only [id_eq, mul_one] using (hasStrictDerivAt_id x).const_mul (env "u1")
    · field_simp

theorem rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor_holds_real :
    rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.HoldsForAllExponents .real :=
  (unweighted_affine_substitutions PowerDerivativeLaws.real).1

theorem rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor_holds_complex :
    rubi06_01_12Rule013PowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  (unweighted_affine_substitutions PowerDerivativeLaws.complex).1

theorem rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor_holds_real :
    rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.HoldsForAllExponents .real :=
  (unweighted_affine_substitutions PowerDerivativeLaws.real).2

theorem rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor_holds_complex :
    rubi06_01_12Rule014PowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  (unweighted_affine_substitutions PowerDerivativeLaws.complex).2

theorem rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor_holds_real :
    rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.HoldsForAllExponents .real :=
  (weighted_affine_substitutions PowerDerivativeLaws.real).1

theorem rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor_holds_complex :
    rubi06_01_12Rule067XPowerTimesPowerOfLinearInSinhOfBinomialInLinearSubstitutionWithAffineDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  (weighted_affine_substitutions PowerDerivativeLaws.complex).1

theorem rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor_holds_real :
    rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.HoldsForAllExponents .real :=
  (weighted_affine_substitutions PowerDerivativeLaws.real).2

theorem rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor_holds_complex :
    rubi06_01_12Rule068XPowerTimesPowerOfLinearInCoshOfBinomialInLinearSubstitutionWithAffineDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  (weighted_affine_substitutions PowerDerivativeLaws.complex).2


end OSR.Rubi
