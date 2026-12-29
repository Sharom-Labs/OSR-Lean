module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules014To099
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_03.ProofsRules014To099OfExpOfBinomialInLinearInClosedForm
import OSR.Toolkit.IncompleteGammaPowers
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # An exponential of nested linear powers, with a positive integral upper gamma shape -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The positive-integer shape permits either sign of the written upper gamma argument. -/
def rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape : CalculusRule := { rubi02_03Rule099ExpOfLinearPowerClosedForm with
  id := "integration.rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:99"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "m") (.int 0), .ne (.var "n") (.int 0),
    .ne (.var "F") (.int 1), .int (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1))),
    .gt (.pow (.app2 .mul (.var "m") (.var "n")) (.int (-1))) (.int 0)] }

noncomputable def rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape.heads : List HeadSemantics := rubi02_03Rule099ExpOfLinearPowerClosedForm.heads

/-- When the shape is a positive integer, the upper gamma factor is defined at every real argument.
The source powers and the written constant inverses already rule out a zero denominator. -/
theorem rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape.heads
      rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape .real := by
  refine ⟨Section08_06.incompleteGamma_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have A := PowerAlgebraLaws.real_with_heads E
  have B := ExponentialBaseLaws.real E
  have gc := Section08_06.IncompleteGammaDerivativeLaws.real (show E.Admits HeadSemantics.real [Heads.incompleteGamma] from hE)
  have gp := Section08_06.IncompleteGammaPowerLaws.real E
  simp [rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape, rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape.heads, rubi02_03Rule099ExpOfLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, gc.head, gc.dom, K.pow_neg_one,
    K.pow_two, -eventually_and] at hcs hF ⊢
  generalize env "F" = F, env "d" = d, env "c" = c, env "a" = a, env "b" = b, env "n" = n, env "m" = m at *
  obtain ⟨hb, hd, hm, hn, h1, ⟨_, k, hk⟩, _, hpos⟩ := hcs
  have h2 := hF.self_of_nhds.1
  have hX := Section02_03.isExponentialBase_nested_monomial B K A hb hd hm hn h2.1 h2.2 (hF.mono fun v h => h.2)
  have hshape : n⁻¹ * m⁻¹ = (k : ℝ) := I.toInt?_eq _ _ |>.1 hk
  have hkpos : (0 : ℝ) < k := hshape ▸ hpos
  have hArg (v : ℝ) (hv : P.powDefined (c * P.pow (a + b * v) n) m) :
      P.powDefined (-(d * P.pow (c * P.pow (a + b * v) n) m * I.ln F)) (n⁻¹ * m⁻¹) ∧
        -(d * P.pow (c * P.pow (a + b * v) n) m * I.ln F) ∈ realIncompleteGammaDomain (n⁻¹ * m⁻¹) := by
    rw [hshape]
    exact ⟨.inr ⟨neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hd (A.ne_zero _ _ hv)) (B.ln_ne _ hX.1 h1)), k, rfl⟩,
      mem_realIncompleteGammaDomain_of_pos_int k hkpos _⟩
  refine ⟨hF.mono fun v h => ?_, ?_⟩
  · have h3 := hArg v h.1.2
    exact ⟨⟨⟨Or.inl ⟨hm, hn⟩, h.1, hX.1⟩, h3.2⟩, ⟨⟨h.1, hX.1⟩, Or.inl ⟨hm, hn⟩, h3.1⟩,
      Or.inl ⟨⟨⟨hb, hm⟩, hn⟩, A.ne_zero _ _ h3.1⟩⟩
  have hu := K.ne_zero _ _ h2.1
  have hV := A.ne_zero _ _ h2.2
  have H := Section02_03.hasDerivAt_incompleteGamma_of_exponential K A gp (hasDerivAt_const_add_const_mul_id a b t) (Section02_03.hasDerivAt_scaled_linear_power_power K h2.1 h2.2)
    (by field_simp) (hArg t h2.2)
  refine ((H.const_mul (-(b * m * n)⁻¹)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · rw [(hX.2 _).2, mul_comm (I.ln F)]
    field_simp
  · simp only [mul_inv]
    ring

/-- At a nonzero real argument the upper gamma and its written denominator power are
    simultaneously defined exactly on the positive-argument or positive-integer-shape chart. -/
theorem Section02_03.real_upper_gamma_and_power_domain (E : HeadInterpretation ℝ) (s w : ℝ) (hw : w ≠ 0) :
    ((PowerExtension.realWithHeads E).powDefined w s ∧ w ∈ realIncompleteGammaDomain s) ↔
      0 < w ∨ ∃ j : ℕ, s = (j : ℝ) + 1 := by
  constructor
  · exact fun h => h.2
  · rintro (h | ⟨j, rfl⟩)
    · exact ⟨.inl h, .inl h⟩
    · refine ⟨.inr ⟨hw, (j : ℤ) + 1, ?_⟩, .inr ⟨j, rfl⟩⟩
      push_cast
      rfl

/-- `2^x` has the written primitive on both sides of zero, even though `-x log 2`
    is negative on the positive half-line. -/
theorem rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape_instance_real :
    let E : HeadInterpretation ℝ := HeadInterpretation.ofList [(Heads.incompleteGamma.sym,
      Heads.incompleteGamma.real.getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun v => if v = "F" then 2 else if v = "a" then 0 else 1
    (∀ c ∈ rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape.body ∧
      DefinedWithPowers I P env rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape.result := by
  norm_num [rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape, rubi02_03Rule099ExpOfLinearPowerClosedFormWithPositiveIntegerGammaShape.heads,
    rubi02_03Rule099ExpOfLinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, HeadInterpretation.ofList, lookupMeaning,
    PowerExtension.realWithHeads, Heads.incompleteGamma, intValue?_intCast]
  exact ⟨.inr ⟨0, by norm_num⟩, .inr ⟨1, by norm_num⟩⟩

end OSR.Rubi
