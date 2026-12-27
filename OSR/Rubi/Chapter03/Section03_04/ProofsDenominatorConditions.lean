module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_04.ProofsRules002To003ByReduction
import OSR.IntegrationFindings

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 3.4 #3 test its parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.4 #3, with the conditions on its denominators only: only `d ≠ 0` is left. -/
def rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions : CalculusRule := { rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate with
  id := rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 3.4 #3, with the conditions on its denominators only"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions.conditions
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions.body rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions.result
      rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions, rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x⁻¹) p)) (q + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow (d + e * v⁻¹) p)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v⁻¹) p) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => d + e * v⁻¹) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_inv hba0).const_mul _).const_add _)).const_mul _)).const_mul
    _).const_add _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q / (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) (q + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t⁻¹) p)) q = W2 at *
  generalize I.ln (c * P.pow (d + e * t⁻¹) p) = ln1 at *
  generalize P.pow (d + e * t⁻¹) p = W3 at *
  generalize hz2 : d + e * t⁻¹ = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz2 hz4
  grind

theorem rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions_holds_real : rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_04Rule003PowerOfLinearInLogOfBinomialPowerReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end OSR.Rubi
