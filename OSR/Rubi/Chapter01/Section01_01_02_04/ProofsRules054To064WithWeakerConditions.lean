module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Weaker conditions for Rules054To064 -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

def rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions : CalculusRule := { rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion with
  id := "integration.rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.4 (e x)^m (a+b x^2)^p (c+d x^2)^q.m:62"
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.conditions rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.body
      rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.result rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions, rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨hX, hD⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_neg_two hx
  have hz : ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ≠ 0 ∧ c + d * x ^ 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hA0, hC0⟩ := hz.self_of_nhds
  have hA := hz.mono fun x h => (Or.inl h.1 : _ ∨ P.powDefined (a + b * x ^ 2) (-1))
  have hC := hz.mono fun x h => (Or.inl h.2 : _ ∨ P.powDefined (c + d * x ^ 2) (-1))
  refine ⟨by tauto, fun Φ h1 h2 => ⟨Or.inl hr, ?_⟩⟩
  convert (h1.const_mul (-(a * (b * c + -(a * d))⁻¹))).add
    (h2.const_mul (c * (b * c + -(a * d))⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_two m hX0]
  generalize P.pow (t) m = X
  generalize hs : b * c + -(a * d) = s at hr ⊢
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  generalize hzC : c + d * t ^ 2 = Cz at hC0 ⊢
  field_simp
  rw [← hs, ← hzA, ← hzC]
  ring

theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_real : rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_complex : rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule062XPowerOverTwoQuadraticBinomialsExpansionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
