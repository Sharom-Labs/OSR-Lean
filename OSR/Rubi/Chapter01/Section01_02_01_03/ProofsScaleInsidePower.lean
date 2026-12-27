module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

/-!
# Substitutions by a square root with the scale inside the powers

Rubi 4.17.3.0 1.2.1.3 #12 substitutes the square root of a linear function, `y = Sqrt[d + e x]`, and takes the powers of `e` out of the new integral for integer exponents.
The variant `ScaleInsidePower` keeps the powers of the original integrand with `x = (y^2 - d)/e`, for all exponents, over ℝ and ℂ.
Only the exponent of the function under the root is still not an integer.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The new integral has the powers of the original one, with `x = (y^2 - d)/e`, so nothing is asked of `n` and `p`. -/
def rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution with
  id := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.app2 .mul (.pow (.var "e") (.int (-1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))))) (.var "n"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app2 .mul (.pow (.var "e") (.int (-1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.pow (.var "e") (.int (-1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "p"))))]
  conditions := [.nint (.var "m"), .ne (.var "e") (.int 0)]
  description := "Rubi 4.17.3.0 1.2.1.3 #12, with the scale e inside the powers, for every n and p" }

theorem rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (R : PowersOfRoots I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower.conditions rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower.body rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower.result rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower.integrals rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower, rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨hq, s0⟩ := hc
  have key := L.eventually_hasStrictDerivAt_root_linear Q R T (α := d) (β := e) hq s0 (hF.mono fun v h => h.1.1)
  refine ⟨2 * e⁻¹, fun v => e * 2⁻¹ * (I.root (d + e * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨⟨h1, h2⟩, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  have back : e⁻¹ * (-1 * d + (d + e * v)) = v := by
    rw [neg_one_mul, neg_add_cancel_left, inv_mul_cancel_left₀ s0]
  simp only [sq, p2, back]
  refine ⟨⟨r, hd, mul_ne_zero (mul_ne_zero s0 (by norm_num)) (inv_ne_zero Y0)⟩, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · generalize I.root (d + e * v) 2 = s at Y0 ⊢
    field_simp

theorem rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower_holds_real : rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower.HoldsForAllExponents .real := rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.real (.real _) (.realWithHeads FieldInterpretation.real.ext) NonintegerPowerImpliesAllPowers.real

theorem rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower_holds_complex : rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_03Rule012TwoLinearPowersTimesQuadraticPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.complex (.complex _) (.complexWithHeads FieldInterpretation.complex.ext) NonintegerPowerImpliesAllPowers.complex

end OSR.Rubi
