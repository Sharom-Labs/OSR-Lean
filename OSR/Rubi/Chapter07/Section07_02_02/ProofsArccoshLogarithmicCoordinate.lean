module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRules001To007
import Mathlib.Data.String.Basic
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# RUBI 7.2.2 #1 over ℝ and ℂ

The substitution `u = a + b arccosh(c x)`, with `cosh (arccosh z) = z`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Change to the inverse-hyperbolic coordinate with any locally defined power. -/
def rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope : CalculusRule :=
  { rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitution with
    id := "integration.rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope"
    conditions := [.ne (.var "b") (.int 0)]
    description := "Substitute the inverse hyperbolic coordinate in the logarithmic weight" }

/-- 7.2.2 #1: rewriting as another integral. -/
private theorem rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (ic : InverseFunctionDerivativeLaws I)
    (chc : ArccoshDerivativeLaws I) (cv : ArccoshValueLaws I) (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope.conditions rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope.body rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope.result rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope.integrals
      rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope.substs := by
  intro env hcs t hF
  simp [rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope, rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hbb, hbc⟩, hbd⟩ := hF
  have hb := hcs
  have hc : c ≠ 0 := by
    rintro rfl
    exact chc.zero (by simpa using hbb.self_of_nhds)
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hr := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have r1 := hr.1.self_of_nhds.1
  obtain ⟨n1, n2⟩ := hr.2.self_of_nhds
  have hz := cv.cosh_arccosh _ hbb.self_of_nhds
  have hs := cv.sinh_arccosh _ hbb.self_of_nhds
  have hA := chc.arccosh _ hbb.self_of_nhds (ic.radicand_ne_zero_of_root_ne_zero r1 n1)
  have e : ∀ y, -(a * b⁻¹) + (a + b * y) * b⁻¹ = y := fun y => by field_simp; ring
  have hh : ContinuousAt (fun x => I.fn .cosh (-(a * b⁻¹) + x * b⁻¹))
      (a + b * I.fn .arccosh (c * t)) :=
    (hasDerivAt_fun_comp (f := fun x => -(a * b⁻¹) + x * b⁻¹) (fc.cosh _)
      (((hasDerivAt_id' (a + b * I.fn .arccosh (c * t))).mul_const _).const_add _)).continuousAt
  have hu1 := hh.eventually_ne (y := 0) (by simp only [e, hz]; exact mul_ne_zero hc ht)
  have hu2 := hu1.mono fun x h => fc.tanh_of _ h
  have hu3 := K.defined_nhds _ _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => a + b * I.fn .arccosh (c * v)) h1
    (((hasDerivAt_fun_comp (f := fun v => c * v) hA ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
      _)).const_mul _).congr_deriv ?_
  simp only [e, fc.tanh_eq, hz, hs]
  clear hu1 hu2 hu3 hh h1 hA hr hbb hbc hbd hz hs e
  generalize P.pow (a + b * I.fn .arccosh (c * t)) n = W
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  field_simp

theorem rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope_holds_real : rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope.HoldsForAllExponents .real :=
  rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real
    ArccoshValueLaws.real TrigAndExpLaws.real

theorem rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope_holds_complex : rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_02Rule001PowerOfLinearInArccoshOverXSubstitutionWithNonzeroSlope_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex ArccoshValueLaws.complex TrigAndExpLaws.complex

end OSR.Rubi
