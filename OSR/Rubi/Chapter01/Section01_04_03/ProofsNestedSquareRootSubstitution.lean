module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionScale
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.DerivedSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Substitution by a linear term plus a square root of a quadratic binomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

local notation "nested30" => rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution

theorem rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws
    [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" (nested30).conditions (nested30).body (nested30).result
      (nested30).integrals (nested30).substs := by
  refine L.substitution_holds_of_symbolic_derivative (derivative% (ruleForSubstitutionVariable nested30))
    (derivative% (ruleForSubstitutedIntegrand nested30)) rfl rfl (by decide) fun env hc t hF _ => ?_
  simp only [rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution] at hc hF ⊢
  read_derived at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  obtain ⟨h1, h2, ha, _, _, _⟩ := hc
  obtain ⟨⟨hR, hS⟩, _, hp⟩ := hF
  have ht := left_ne_zero_of_mul hp
  have hU := right_ne_zero_of_mul hp
  have sU := L.root_sq _ hR
  generalize I.root (c + d * t ^ 2) 2 = u at *
  have hQ : c + d * t ^ 2 ≠ 0 := sU ▸ pow_ne_zero 2 hU
  have hg : a * t + b * u ≠ 0 := by
    have e : (a * t + b * u) * (a * t - b * u) = a := by
      linear_combination t ^ 2 * h1 - b ^ 2 * sU - h2
    exact left_ne_zero_of_mul (e ▸ ha)
  have hxg : a * t ^ 2 + b * t * u ≠ 0 := by
    rw [show a * t ^ 2 + b * t * u = t * (a * t + b * u) by ring]
    exact mul_ne_zero ht hg
  -- The transformed radicand is twice the original outer radicand.
  have e : 1 + (a * t + b * u) ^ 2 * a⁻¹ = 2 * (a * t ^ 2 + b * t * u) := by
    field_simp
    linear_combination -t ^ 2 * h1 + b ^ 2 * sU + h2
  have h₂ : I.lt 0 (2 : 𝕜) := O.lt_ofNat 2
  have hd := S.scale 2 _ (-(2 : 𝕜)⁻¹) (.inr h₂) two_ne_zero (L.root_pow _ _ hS hxg)
  have hd' := L.root_of_half _ _ 0 hd (by simp)
  have sW := L.root_sq _ hS
  have hW : I.root (a * t ^ 2 + b * t * u) 2 ≠ 0 := fun h => hxg (by rw [← sW, h, zero_pow two_ne_zero])
  have h2def := (L.root_of_pos _ h₂).1
  have h2sq := L.root_sq _ h2def
  have h2nz : I.root 2 2 ≠ 0 := fun h => (two_ne_zero : (2 : 𝕜) ≠ 0) (by simpa [h] using h2sq.symm)
  rw [e, S.root _ _ h₂ hS]
  refine ⟨⟨hR, hQ⟩, ⟨⟨⟨ha, hd'⟩, mul_ne_zero h2nz hW⟩, mul_ne_zero two_ne_zero hxg⟩, ⟨h2def, ha⟩, ?_⟩
  generalize I.root (a * t ^ 2 + b * t * u) 2 = w at *
  generalize I.root 2 2 = k at *
  rw [← sU]
  field_simp
  linear_combination (norm := ring1) t ^ 2 * h1 + a * sW

/-- Instance: `a = b = d = 1`, `c = -1`, at `x = 2`. -/
theorem rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_real :
    (nested30).HoldsForAllExponents .real :=
  rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws
    InterpretationLaws.real .real .real

/-- Instance: `a = b = d = 1`, `c = -1`, at `x = 2`. -/
theorem rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_complex :
    (nested30).HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule030SqrtOfSumOfXPowerAndXOverProductOfXAndSqrtQuadraticBinomialSubstitution_holds_of_laws
    InterpretationLaws.complex .complex .complex

end OSR.Rubi
