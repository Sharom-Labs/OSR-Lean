module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.1.2.8: substitution of a square root

Rules with `y = √(α + β x)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (R : PowersOfRoots I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  obtain ⟨hq, ⟨i, rfl⟩, ⟨j, rfl⟩, d0⟩ := hc
  have key := L.eventually_hasStrictDerivAt_root_linear Q R T (α := c) (β := d) hq d0 (hF.mono fun v h => h.1.2)
  refine ⟨2 * P.pow e (i : 𝕜) * (P.pow d ((i : 𝕜) + 2 * j + 1))⁻¹, fun v => d * 2⁻¹ * (I.root (c + d * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨⟨h1, h2⟩, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  rw [show I.root (c + d * v) 2 ^ 4 = (I.root (c + d * v) 2 ^ 2) ^ 2 by ring, sq, p2]
  have e0 : e ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  have v0 : v ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ h1)
  obtain ⟨g1, g2⟩ := L.scaled_pow_eq_zpow_mul_pow (U := -1 * c + (c + d * v)) (s := d) (L.pow.int_defined v i v0) d0 (by ring)
  obtain ⟨k1, k2⟩ := L.scaled_pow_eq_zpow_mul_pow (U := e * v) (s := e) (L.pow.int_defined v i v0) e0 rfl
  obtain ⟨l1, l2⟩ := L.scaled_pow_eq_zpow_mul_pow (U := b * c ^ 2 + a * d ^ 2 + -1 * 2 * b * c * (c + d * v) + b * (c + d * v) ^ 2) (s := d ^ 2) h3 (pow_ne_zero 2 d0) (by ring)
  have c1 : (i : 𝕜) + 2 * j + 1 = ((i + 2 * j + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have c2 : d ^ (i + 2 * j + 1) = d ^ i * (d ^ 2) ^ j * d := by
    rw [zpow_add_one₀ d0, zpow_add₀ d0, zpow_mul]; norm_cast
  have z1 := zpow_ne_zero i d0
  have z2 := zpow_ne_zero j (pow_ne_zero 2 d0)
  rw [c1, L.pow.pow_int d, c2, g2, l2, k2]
  refine ⟨⟨r, hd, mul_ne_zero (mul_ne_zero d0 (by norm_num)) (inv_ne_zero Y0)⟩,
    ⟨⟨L.pow.int_defined _ _ e0, .inr (L.pow.int_defined _ _ d0), mul_ne_zero (mul_ne_zero z1 z2) d0⟩, rfl⟩, ⟨⟨.inr p1, g1⟩, l1⟩, ?_⟩
  rw [L.pow.pow_int e]
  field_simp

theorem rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real : rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (.real _) (.realWithHeads FieldInterpretation.real.ext) NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_complex : rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule002XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) (.complexWithHeads FieldInterpretation.complex.ext) NonintegerPowerImpliesAllPowers.complex

theorem rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (R : PowersOfRoots I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  obtain ⟨hq, ⟨i, rfl⟩, ⟨j, rfl⟩, e0⟩ := hc
  have key := L.eventually_hasStrictDerivAt_root_linear Q R T (α := 0) (β := e) hq e0 (hF.mono fun v h => by simpa using h.1.1)
  simp only [zero_add] at key
  refine ⟨2 * (P.pow e ((i : 𝕜) + 2 * j + 1))⁻¹, fun v => e * 2⁻¹ * (I.root (e * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨⟨h1, h2⟩, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  rw [show I.root (e * v) 2 ^ 4 = (I.root (e * v) 2 ^ 2) ^ 2 by ring, sq, p2]
  obtain ⟨g1, g2⟩ := L.scaled_pow_eq_zpow_mul_pow (U := e * c + d * (e * v)) (s := e) h2 e0 (by ring)
  obtain ⟨l1, l2⟩ := L.scaled_pow_eq_zpow_mul_pow (U := a * e ^ 2 + b * (e * v) ^ 2) (s := e ^ 2) h3 (pow_ne_zero 2 e0) (by ring)
  have c1 : (i : 𝕜) + 2 * j + 1 = ((i + 2 * j + 1 : ℤ) : 𝕜) := by push_cast; rfl
  have c2 : e ^ (i + 2 * j + 1) = e ^ i * (e ^ 2) ^ j * e := by
    rw [zpow_add_one₀ e0, zpow_add₀ e0, zpow_mul]; norm_cast
  have z1 := zpow_ne_zero i e0
  have z2 := zpow_ne_zero j (pow_ne_zero 2 e0)
  rw [c1, L.pow.pow_int e, c2, g2, l2]
  refine ⟨⟨r, hd, mul_ne_zero (mul_ne_zero e0 (by norm_num)) (inv_ne_zero Y0)⟩,
    ⟨⟨.inr (L.pow.int_defined _ _ e0), mul_ne_zero (mul_ne_zero z1 z2) e0⟩, rfl⟩, ⟨⟨.inr p1, g1⟩, l1⟩, ?_⟩
  field_simp

theorem rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_real : rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .real := rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.real (.real _) (.realWithHeads FieldInterpretation.real.ext) NonintegerPowerImpliesAllPowers.real

theorem rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_complex : rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_08Rule003XPowerTimesLinearPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) (.complexWithHeads FieldInterpretation.complex.ext) NonintegerPowerImpliesAllPowers.complex

end OSR.Rubi
