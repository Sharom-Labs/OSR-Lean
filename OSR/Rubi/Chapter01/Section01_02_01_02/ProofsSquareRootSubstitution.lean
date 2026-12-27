module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules084To128WithRootsOfQuadraticAndGeneralForms
public import OSR.Toolkit.LocallyConstantFactor
public import OSR.Toolkit.SquareRootCalc
public import OSR.Toolkit.SubstitutionBoundaryTerm
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.2.1.2: substitution of a square root

Rules with `y = √(α + β x)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (R : PowersOfRoots I P) (T : NonintegerPowerImpliesAllPowers P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution.conditions rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution.body rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution.result rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution.integrals rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "c" = c at hc hF ⊢
  have hq := hc
  have key := L.eventually_hasStrictDerivAt_root_linear Q R T (α := 0) (β := 1) hq one_ne_zero (hF.mono fun v h => by simpa using h.1)
  simp only [zero_add, one_mul] at key
  refine ⟨2, fun v => 2⁻¹ * (I.root v 2)⁻¹, ?_⟩
  filter_upwards [hF, key] with v ⟨h1, h2, h3⟩ ⟨r, Y0, sq, hd, p1, p2⟩
  have e : a + b * I.root v 2 ^ 2 + c * I.root v 2 ^ 4 = a + b * v + c * v ^ 2 := by
    rw [show I.root v 2 ^ 4 = (I.root v 2 ^ 2) ^ 2 by ring, sq]
  rw [e, p2]
  refine ⟨⟨r, hd, mul_ne_zero (by norm_num) (inv_ne_zero Y0)⟩, rfl, ⟨.inr p1, h2, h3⟩, ?_⟩
  field_simp

theorem rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution_holds_real : rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution.HoldsForAllExponents .real := rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.real (.real _) (.realWithHeads FieldInterpretation.real.ext) NonintegerPowerImpliesAllPowers.real

theorem rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution_holds_complex : rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_02Version4_16Rule089XPowerOverSqrtQuadraticSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) (.complexWithHeads FieldInterpretation.complex.ext) NonintegerPowerImpliesAllPowers.complex

end OSR.Rubi
