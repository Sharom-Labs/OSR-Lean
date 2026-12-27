module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_05.ProofsRule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitution
public import OSR.Rubi.Chapter07.Section07_03_05.ProofsRule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitution
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 7.3.5 #5 and #6 test their parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- Rubi 4.17.3.0 7.3.5 #5, with the conditions on its denominators only: only `d e - c f = 0` and `d ≠ 0` is left. -/
def rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions : CalculusRule := { rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate with
  id := rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.5 #5, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions.conditions
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions.body rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions.result
      rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions.integrals rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions, rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x) ^ 2)) (-1)
    :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh x :=
    ic.arctanh_nhds _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh x) p :=
    (((hasDerivAt_fun_comp (f := fun x => x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
      (hasDerivAt_id' (c + d * t))).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c + d * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c + d * t) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : 1 + (-(c + d * t) ^ 2) = z4 at *
  field_simp

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions_holds_real : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions_holds_complex : rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule005LinearPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- Rubi 4.17.3.0 7.3.5 #6, with the conditions on its denominators only: only `d e - c f = 0` and `d ≠ 0` is left. -/
def rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions : CalculusRule := { rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate with
  id := rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 7.3.5 #6, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions.conditions
      rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions.body rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions.result
      rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions.integrals rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions.substs := by
  intro env hcs t hF
  simp [rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions, rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c + d * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c + d * x)⁻¹ ^ 2))
    (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (f * x * d⁻¹) m :=
    (((hasDerivAt_id' (c + d * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (c + d * t) * d⁻¹) m
      have hw := hba.self_of_nhds
      rw [show e + f * t = f * (c + d * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (c + d * t), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbb0 : c + d * t ≠ 0)) fun _ hw => Or.inl hw
  have hu3 : ∀ᶠ x in 𝓝 (c + d * t), I.fnDefined UnaryOperation.arctanh (x⁻¹) :=
    ((hasDerivAt_id' (c + d * t)).fun_inv hbb0).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (c + d * t), P.powDefined (a + b * I.fn UnaryOperation.arctanh (x⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => x⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      ((hasDerivAt_id' (c + d * t)).fun_inv hbb0)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => c + d * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (c + d * t) * d⁻¹ = e + f * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c + d * t)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c + d * t)⁻¹) = z1 at *
  generalize P.pow (e + f * t) m = W2 at *
  have hfa1 : 1 + (-(c + d * t)⁻¹ ^ 2) = (1 + (-(c + d * t) ^ 2)) * (-((c + d * t) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c + d * t) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c + d * t) ^ 2) = zW at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions_holds_real : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions_holds_complex : rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule006LinearPowerTimesPowerOfLinearInArccothOfLinearSubstitutionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end OSR.Rubi
