module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

/-!
# Substitutions by a square root with the scale inside the powers

Rubi 4.17.3.0 1.1.2.8 #2 and #3 substitute the square root of a linear function, for example `y = Sqrt[c + d x]`, and take the powers of `d` out of the new integral for integer exponents.
The variants `ScaleInsidePower` keep the powers of the original integrand with `x = (y^2 - c)/d`, for all exponents, over ℝ and ℂ.
Only the exponent of the function under the root is still not an integer.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The new integral has the powers of the original one, with `x = (y^2 - c)/d`, so nothing is asked of `m` and `p`. -/
def rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution with
  id := rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "d") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1))) (.pow (.app2 .mul (.var "e") (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2))))) (.var "m"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.pow (.var "d") (.int (-1))) (.app2 .add (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.int 2)))) (.int 2)))) (.var "p"))))]
  conditions := [.nint (.var "n"), .ne (.var "d") (.int 0)]
  description := "Rubi 4.17.3.0 1.1.2.8 #2, with the scale d inside the powers, for every m and p" }

theorem rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (R : PowersOfRoots I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.conditions rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.body rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.result rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.integrals rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower, rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  obtain ⟨hq, s0⟩ := hc
  have key := L.eventually_hasStrictDerivAt_root_linear Q R T (α := c) (β := d) hq s0 (hF.mono fun v h => h.1.2)
  refine ⟨2 * d⁻¹, fun v => d * 2⁻¹ * (I.root (c + d * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨⟨h1, h2⟩, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  have back : d⁻¹ * (-1 * c + (c + d * v)) = v := by
    rw [neg_one_mul, neg_add_cancel_left, inv_mul_cancel_left₀ s0]
  simp only [sq, p2, back]
  refine ⟨⟨r, hd, mul_ne_zero (mul_ne_zero s0 (by norm_num)) (inv_ne_zero Y0)⟩, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · generalize I.root (c + d * v) 2 = s at Y0 ⊢
    field_simp

theorem rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_real : rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .real := rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.real (.real _) (.realWithHeads FieldInterpretation.real.ext) NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_complex : rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.complex (.complex _) (.complexWithHeads FieldInterpretation.complex.ext) NonintegerPowerImpliesAllPowers.complex

/-- The new integral has the powers of the original one, with `x = y^2/e`, so nothing is asked of `n` and `p`. -/
def rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower : CalculusRule := { rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution with
  id := rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int 2) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app2 .mul (.pow (.var "e") (.int (-1))) (.pow (.var "x") (.int 2))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.pow (.var "e") (.int (-1))) (.pow (.var "x") (.int 2))) (.int 2)))) (.var "p"))))]
  conditions := [.nint (.var "m"), .ne (.var "e") (.int 0)]
  description := "Rubi 4.17.3.0 1.1.2.8 #3, with the scale e inside the powers, for every n and p" }

theorem rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (R : PowersOfRoots I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.conditions rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.body rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.result rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.integrals rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower, rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  obtain ⟨hq, s0⟩ := hc
  have key := L.eventually_hasStrictDerivAt_root_linear Q R T (α := 0) (β := e) hq s0 (hF.mono fun v h => by simpa using h.1.1)
  simp only [zero_add] at key
  refine ⟨2 * e⁻¹, fun v => e * 2⁻¹ * (I.root (e * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨⟨h1, h2⟩, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  have back : e⁻¹ * (e * v) = v := inv_mul_cancel_left₀ s0 v
  simp only [sq, p2, back]
  refine ⟨⟨r, hd, mul_ne_zero (mul_ne_zero s0 (by norm_num)) (inv_ne_zero Y0)⟩, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · generalize I.root (e * v) 2 = s at Y0 ⊢
    field_simp

theorem rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_real : rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .real := rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.real (.real _) (.realWithHeads FieldInterpretation.real.ext) NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_complex : rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitutionScaleInsidePower_holds_of_laws InterpretationLaws.complex (.complex _) (.complexWithHeads FieldInterpretation.complex.ext) NonintegerPowerImpliesAllPowers.complex

end OSR.Rubi
