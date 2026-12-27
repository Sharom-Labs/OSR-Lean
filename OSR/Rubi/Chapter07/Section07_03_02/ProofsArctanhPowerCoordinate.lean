module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.ProofsRule005PowerOfLinearInArctanhOfXPowerOverXSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer

/-! # Substitution of `x^n` in an inverse hyperbolic weight divided by `x` -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Substitution of `x^n` for every outer power, with the nonzero divisor `n`. -/
def rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent : CalculusRule :=
  { rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate with
    id := "integration.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent"
    conditions := [.ne (.var "n") (.int 0)]
    description := "Substitute the power coordinate with only the nonzero exponent divisor" }

private theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent.conditions
      rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent.body rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent.result
      rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent.integrals rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent.substs := by
  intro env hcs t hF
  simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent, rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hn1 := hcs
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.arctanh (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (ic.arctanh_nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hw := al.ne_zero _ _ hba.self_of_nhds
  have ht := K.ne_zero _ _ hba.self_of_nhds
  field_simp


theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent_holds_real : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent.HoldsForAllExponents .real :=
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent_holds_complex : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- Substitution of `x^n` for every outer power, with the nonzero divisor `n`. -/
def rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent : CalculusRule :=
  { rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate with
    id := "integration.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent"
    conditions := [.ne (.var "n") (.int 0)]
    description := "Substitute the power coordinate with only the nonzero exponent divisor" }

private theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent.conditions
      rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent.body rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent.result
      rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent.integrals rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent.substs :=
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01WithNonzeroExponent_holds_of_laws I P K ic al

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent_holds_real : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent.HoldsForAllExponents .real :=
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent_holds_complex : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionWithNonzeroExponent_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end OSR.Rubi
