module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The product of the two nonzero affine bases can be raised to the common integral order on or off the cut. -/
def rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder : CalculusRule :=
  { rubi01_01_01_03Rule069ThreeLinearPowersSubstitution with
    id := "integration.rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder"
    conditions := .int (.var "p") :: rubi01_01_01_03Rule069ThreeLinearPowersSubstitution.conditions }

def rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder.heads : List HeadSemantics := []

theorem rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder_holds_complex :
    rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder.heads .complex :=
  .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder.heads], fun E _ => ?_⟩
  change SubstitutionHoldsForAllExponents _ _ "x" rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder.conditions
    rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder.body rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder.result _ _
  refine Toolkit.substitutionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi01_01_01_03Rule069ThreeLinearPowersSubstitutionAtIntegralCommonOrder, rubi01_01_01_03Rule069ThreeLinearPowersSubstitution, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [L.pow.pow_two, L.pow.pow_neg_one] at *
  have two : (FieldInterpretation.complex.withHeadInterpretation E).toInt? 2 = some 2 := intValue_complex_two
  have neg : (FieldInterpretation.complex.withHeadInterpretation E).toInt? (-1) = some (-1) := intValue_complex_neg_one
  simp only [two, neg, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, false_implies, true_implies, true_or, true_and]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "m" = m, env "p" = p at *
  obtain ⟨⟨j, hj⟩, rfl, hrel, b0, -, d0, -, f0, -⟩ := hc
  have eQ (v : ℂ) : c * e + (d * e + c * f) * v + d * f * v ^ 2 = (c + d * v) * (e + f * v) := by ring
  have eH (v : ℂ) : c * e + -1 * (d * e + c * f) ^ 2 * (4 * d * f)⁻¹ + d * f * (a + b * v) ^ 2 * (b ^ 2)⁻¹ =
      (c + d * v) * (e + f * v) := by
    obtain rfl : a = b * (d * e + c * f) * (2 * d * f)⁻¹ := by field_simp; linear_combination -hrel
    field_simp
    ring
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined ((c + d * v) * (e + f * v)) p :=
    hF.mono fun _ ⟨⟨_, dV⟩, dW⟩ =>
      .inr ⟨mul_ne_zero (L.pow.ne_zero _ _ dV) (L.pow.ne_zero _ _ dW), j, ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq p j).1 hj⟩
  obtain ⟨⟨-, dV⟩, dW⟩ := hF.self_of_nhds
  have sV := hasLogarithmicDerivativeAt_linear (L.pow.ne_zero _ _ dV)
  have sW := hasLogarithmicDerivativeAt_linear (L.pow.ne_zero _ _ dW)
  refine ⟨fun v => (PowerExtension.complexWithHeads E).pow (c + d * v) p * (PowerExtension.complexWithHeads E).pow (e + f * v) p *
    (b * (PowerExtension.complexWithHeads E).pow ((c + d * v) * (e + f * v)) p)⁻¹, fun v => a + b * v, b,
    by simpa using ((hasStrictDerivAt_id t).const_mul b).const_add a, b0, ?_, ?_, ?_⟩
  · exact (((sV.pow L dV).mul (sW.pow L dW)).mul (((HasLogarithmicDerivativeAt.const b0 t).mul
      ((sV.mul sW).pow L hd.self_of_nhds)).inv)).hasDerivAt_zero (by ring)
  · have h0 := L.alg.ne_zero _ _ hd.self_of_nhds
    dsimp only
    rw [eH]
    generalize (PowerExtension.complexWithHeads E).pow ((c + d * t) * (e + f * t)) p = Z at *
    field_simp
  · filter_upwards [hF, hd] with v ⟨⟨h1, h2⟩, h3⟩ h4
    rw [eH, eQ]
    exact ⟨rfl, ⟨h1, ⟨.inl (mul_ne_zero (mul_ne_zero (show (4 : ℂ) ≠ 0 by norm_num) d0) f0), .inl (pow_ne_zero 2 b0)⟩, h4⟩,
      ⟨⟨h2, h3⟩, h4, .inl (mul_ne_zero b0 (L.alg.ne_zero _ _ h4))⟩, rfl⟩

end OSR.Rubi
