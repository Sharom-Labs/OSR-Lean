module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.2.9: substitution of a square root

Rules with `y = √(α + β x)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (R : PowersOfRoots I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨hq, ⟨i, rfl⟩, ⟨j, rfl⟩, e0⟩ := hc
  have key := L.eventually_hasStrictDerivAt_root_linear Q R T (α := d) (β := e) hq e0 (hF.mono fun v h => h.1.1)
  refine ⟨2 * (P.pow e ((i : 𝕜) + 2 * j + 1))⁻¹, fun v => e * 2⁻¹ * (I.root (d + e * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨⟨h1, h2⟩, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  rw [show I.root (d + e * v) 2 ^ 4 = (I.root (d + e * v) 2 ^ 2) ^ 2 by ring, sq, p2]
  obtain ⟨g1, g2⟩ := L.scaled_pow_eq_zpow_mul_pow (U := e * f + -1 * d * g + g * (d + e * v)) (s := e) h2 e0 (by ring)
  obtain ⟨l1, l2⟩ := L.scaled_pow_eq_zpow_mul_pow (U := c * d ^ 2 + a * e ^ 2 + -1 * 2 * c * d * (d + e * v) + c * (d + e * v) ^ 2) (s := e ^ 2) h3 (pow_ne_zero 2 e0) (by ring)
  have c1 : (i : 𝕜) + 2 * j + 1 = ((i + 2 * j + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have c2 : e ^ (i + 2 * j + 1) = e ^ i * (e ^ 2) ^ j * e := by
    rw [zpow_add_one₀ e0, zpow_add₀ e0, zpow_mul]; norm_cast
  have z1 := zpow_ne_zero i e0
  have z2 := zpow_ne_zero j (pow_ne_zero 2 e0)
  rw [c1, L.pow.pow_int e, c2, g2, l2]
  refine ⟨⟨r, hd, mul_ne_zero (mul_ne_zero e0 (by norm_num)) (inv_ne_zero Y0)⟩,
    ⟨⟨.inr (L.pow.int_defined _ _ e0), mul_ne_zero (mul_ne_zero z1 z2) e0⟩, rfl⟩, ⟨⟨.inr p1, g1⟩, l1⟩, ?_⟩
  field_simp

theorem rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution_holds_real : rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (.real _) (.realWithHeads FieldInterpretation.real.ext) NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution_holds_complex : rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule011TwoLinearPowersTimesQuadraticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) (.complexWithHeads FieldInterpretation.complex.ext) NonintegerPowerImpliesAllPowers.complex

end OSR.Rubi
