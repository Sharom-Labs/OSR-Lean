module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules028To041WithPowersOfQuadratic
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsWithPrincipalValuesByRotation

@[expose] public section

/-!
# The quadratic quotient substitution at a principal constant root

The square root of the constant discriminant has a value on the entire complex plane.
Only the discriminant's nonzero test is needed; the moving square root keeps its cut.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

private abbrev quotientRule := rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution

private abbrev discriminant : Expr :=
  .app2 .add (.pow (.var "e") (.int 2))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))

private theorem discriminant_root_defined (I : FieldInterpretation ℂ) (P : PowerExtension I)
    (env : String → ℂ) :
    ConditionHoldsWithPrincipalValues I P .complex env (.defined (.app2 .root discriminant (.int 2))) := by
  simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, discriminant, Expr.variesWith,
    PrincipalDomain.complex, evalWithPowers, intValue?_eq_some_iff, Function.comp_def, Expr.varList]

/-- The printed substitution needs a nonzero discriminant but no cut on its stationary root. -/
def rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot : CalculusRule :=
  { rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution with
    id := "integration.rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.6 (g+h x)^m (a+b x+c x^2)^p (d+e x+f x^2)^q:27"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .ne (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

noncomputable def rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot.heads : List HeadSemantics := rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution.heads

private abbrev principalRule :=
  rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot

private theorem original_conditions (I : FieldInterpretation ℂ) (P : PowerExtension I)
    (env : String → ℂ)
    (hc : ∀ c ∈ principalRule.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) :
    ∀ c ∈ quotientRule.conditions, ConditionHoldsWithPrincipalValues I P .complex env c := by
  intro c hc'
  have hsplit : quotientRule.conditions = principalRule.conditions ++ [.defined (.app2 .root discriminant (.int 2))] := rfl
  rw [hsplit, List.mem_append, List.mem_singleton] at hc'
  rcases hc' with h | rfl
  · exact hc _ h
  · exact discriminant_root_defined I P env

theorem rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot.heads
      rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot .complex := by
  obtain ⟨hh, H⟩ := rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution_holds_complex
  refine ⟨hh, fun E hE => ?_⟩
  obtain ⟨thin, excl, main⟩ := H E hE
  refine ⟨?_, ?_, ?_⟩
  · intro hne env hc t hbody
    exact thin hne env (original_conditions _ _ env hc) t hbody
  · intro env hc t hbody
    exact excl env (original_conditions _ _ env hc) t hbody
  · simp only [CalculusRule.HoldsOnDomain]
    intro env hc t hbody
    exact main env (original_conditions _ _ env hc) t hbody

/-- The all-ones data have discriminant `-3`, while the moving radical at `x = 1` has argument `3`. -/
theorem quadratic_quotient_negative_discriminant_instance :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun _ => 1
    let r := rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues I P .complex env c) ∧
      P.pow (env "e") 2 - 4 * env "d" * env "f" = -3 ∧
      HasValueOffCuts I P .complex r.varyingVariables env r.body := by
  norm_num [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot,
    rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, discriminant,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, evalWithPowers, Expr.variesWith, Expr.varList, Expr.closed,
    PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex,
    Complex.slitPlane, Complex.cpow_ofNat, intValue?_eq_some_iff]
  left
  intro h
  have hsq : ComplexFunctions.sqrt (3 : ℂ) ^ 2 = 3 := by simp [ComplexFunctions.sqrt]
  rw [h] at hsq
  norm_num at hsq

/-- Setting `e = b = 0` makes the residual denominator identically zero, not a valid zero-times-integral case. -/
theorem quadratic_quotient_zero_linear_coefficient_pole :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let r := rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot
    let env : String → ℂ := fun k => if k = "b" ∨ k = "e" then 0 else 1
    ∀ y : ℂ, ¬ HasValueOffCuts I P .complex r.varyingVariables (Function.update env "x" y) r.integrals[0]!.2 := by
  intro I P r env y
  norm_num [I, P, r, env,
    rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAtPrincipalRoot,
    rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts,
    evalWithPowers, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
    FieldInterpretation.complex, PowerExtension.complex, Complex.slitPlane,
    Complex.cpow_ofNat, intValue?_eq_some_iff]

end OSR.Rubi
