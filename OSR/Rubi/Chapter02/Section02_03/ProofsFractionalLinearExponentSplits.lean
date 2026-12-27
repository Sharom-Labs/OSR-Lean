module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.ProofsRules037To041
import OSR.FractionalPower.PrincipalValues.ExponentialBases

@[expose] public section
noncomputable section

/-! # Splitting an affine fraction in an exponential -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Split the affine fraction into its constant and reciprocal parts. -/
def rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions : CalculusRule := { rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate with
  id := "integration.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions"
  legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:33"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions.conditions
      rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions.body
      rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions.result rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions, rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_neg_one] at *
  have hd := hcs
  obtain ⟨hX, hC, hU⟩ := hF
  have ne (x : 𝕜) (h : ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1)) : c + d * x ≠ 0 :=
    K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  have e1 (x : 𝕜) (h : c + d * x ≠ 0) : e + f * (a + b * x) * (c + d * x)⁻¹ =
      (d * e + b * f) * d⁻¹ + -(f * (b * c + -(a * d)) * (d * (c + d * x))⁻¹) := by
    generalize hz : c + d * x = z at *
    field_simp
    subst hz
    ring
  refine ⟨⟨hX, ⟨Or.inl hd, hC.mono fun x h => Or.inl ⟨hd, ne x h⟩⟩,
    (hC.and hU).mono fun x h => e1 x (ne x h.1) ▸ h.2⟩, fun Φ h1 => ?_⟩
  rw [e1 t (ne t hC.self_of_nhds)]
  exact h1

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions_holds_real : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions_holds_complex : rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e", "f"] (by decide) <|
  rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewritingWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
