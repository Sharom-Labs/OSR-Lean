module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionDomain

/-!
# The substitution `y = b + 2 c x` with the constant inside the power

Rubi 4.17.3.0 1.2.1.1 #18 takes the constant of `a + b x + c x^2 = (4 a c - b^2 + y^2)/(4 c)` out of the power, for an integer `p` or `4 a - b^2/c > 0`.
The variant `ScaleInsidePower` keeps it inside, and then only `c ≠ 0` is needed, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `((4 a c - b^2 + y^2)/(4 c))^p` in place of a constant times `(1 - y^2/(b^2 - 4 a c))^p` in the new integral: the only condition is `c ≠ 0`. -/
def rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_02_01_01Rule018QuadraticPowerSubstitution with
  id := rubi01_02_01_01Rule018QuadraticPowerSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.pow (.var "x") (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1)))) (.var "p")))]
  conditions := [.ne (.var "c") (.int 0)]
  description := "Rubi 4.17.3.0 1.2.1.1 #18, with the constant inside the power, for every p" }

theorem rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower.conditions rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower.body rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower.result rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower.integrals rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower, rubi01_02_01_01Rule018QuadraticPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  have c0 : c ≠ 0 := hc
  have c2 : 2 * c ≠ 0 := mul_ne_zero two_ne_zero c0
  have c4 : 4 * c ≠ 0 := mul_ne_zero (by norm_num) c0
  have hd : ∀ v, HasStrictDerivAt (fun w => b + 2 * c * w) (2 * c) v := fun v =>
    (((hasStrictDerivAt_id v).const_mul (2 * c)).const_add b).congr_deriv (by simp)
  refine ⟨(2 * c)⁻¹, fun _ => 2 * c, ?_⟩
  filter_upwards [hF] with v h
  have e1 : (4 * a * c + -1 * b ^ 2 + (b + 2 * c * v) ^ 2) * (4 * c)⁻¹ = a + b * v + c * v ^ 2 := by
    field_simp
    ring
  rw [e1]
  refine ⟨⟨hd v, c2⟩, ?_, ?_, ?_⟩
  · tauto
  · exact ⟨c4, h⟩
  · field_simp

theorem rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower_holds_real : rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower.HoldsForAllExponents .real := rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower_holds_complex : rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_01Rule018QuadraticPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.complex

end OSR.Rubi
