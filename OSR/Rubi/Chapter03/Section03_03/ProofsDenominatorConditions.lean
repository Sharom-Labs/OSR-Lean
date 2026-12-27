module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.ProofsRule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution
public import OSR.Rubi.Chapter03.Section03_03.ProofsRules024To025OfXPowerAndBinomialPowerAndPowerOfLinearInLogOfLinearPower
public import OSR.Rubi.Chapter03.Section03_03.ProofsRules039To043OfPowerOfLinearInLogOfLinearPower
public import OSR.Rubi.Chapter03.Section03_03.ProofsRules052To057
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Rubi.Stated.Common

/-!
# Reductions with the conditions on the denominators only

Rubi 4.17.3.0 3.3 #23, #25, #39 and #56 test their parameters to decide when to use the formula.
The variants `DenominatorConditions` keep only what the result divides by and the equations between the coefficients: the formulas hold wherever the integrand has values.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.3 #23, with the conditions on its denominators only: only `e f - d g = 0` and `e ≠ 0` is left. -/
def rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions : CalculusRule := { rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate with
  id := rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.id ++ "DenominatorConditions"
  legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:20"
  description := "Rubi 4.17.3.0 3.3 #23, with the conditions on its denominators only"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0), .ne (.var "e") (.int 0)] }

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.conditions
      rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.body rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.result
      rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.integrals rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions, rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (g * x * e⁻¹) q :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (g * (d + e * t) * e⁻¹) q
      have hw := hba.self_of_nhds
      rw [show f + g * t = g * (d + e * t) * e⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined ((e * h + (-(d * i))) * e⁻¹ + i * x * e⁻¹) r :=
    ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹) r
      have hw := hbb.self_of_nhds
      rw [show h + i * t = (e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp_div (f := fun x => x) hbc.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbd.self_of_nhds)
  have hu5 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow x n) (lc.ln _ hbd.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => x) hbc.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbe.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : g * (d + e * t) * e⁻¹ = f + g * t := by
    field_simp
    grind
  have ha2 : (e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹ = h + i * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hba hbb hbc hbd hbe h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) q = W2 at *
  generalize P.pow (h + i * t) r = W3 at *
  generalize P.pow (d + e * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : h + i * t = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_real : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- Rubi 4.17.3.0 3.3 #25, with the conditions on its denominators only: only `m = r - 1` and `g r (q + 1) ≠ 0` is left. -/
def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions : CalculusRule := { rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate with
  id := rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 3.3 #25, with the conditions on its denominators only"
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))), .ne (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int 0)] }

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions.conditions
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions.body rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions.result
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions, rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, ⟨⟨hn2, hn3⟩, hn4⟩⟩ := hcs
  subst he1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbf.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => f + g * P.pow v r) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbf.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbe.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbd.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbf0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbf0)).symm
  have hp2 : P.pow (f + g * P.pow t r) (q + 1) = P.pow (f + g * P.pow t r) q * (f + g * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize P.pow (f + g * P.pow t r) (q + 1) = W3 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * P.pow t r) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize P.pow t (r + (-1)) = W6 at *
  generalize P.pow t r = W7 at *
  generalize hz3 : f + g * W7 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  generalize hz6 : a + b * ln1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3 hz4 hz6
  grind

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions_holds_real : rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.3 #39, with the conditions on its denominators only: only `2 m ≠ 0` is left. -/
def rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions : CalculusRule := { rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate with
  id := rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate.id ++ "DenominatorConditions"
  description := "Rubi 4.17.3.0 3.3 #39, with the conditions on its denominators only"
  conditions := [.ne (.app2 .mul (.int 2) (.var "m")) (.int 0)] }

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions.conditions
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions.body rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions.result
      rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions, rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero _ _ hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_fun_comp (f := fun v => f * P.pow v m) (lc.ln _ hbb.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).fun_pow 2).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbe.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbd.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbc.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (f * P.pow t m) = ln2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz3 hz5
  grind

theorem rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions_holds_real : rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_03Rule039LogOfXPowerTimesPowerOfLinearInLogOfLinearPowerOverXReductionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Rubi 4.17.3.0 3.3 #56, with the conditions on its denominators only: only `l ≠ 0` is left. -/
def rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions : CalculusRule := { rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate with
  id := rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.id ++ "DenominatorConditions"
  legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:46"
  description := "Rubi 4.17.3.0 3.3 #56, with the conditions on its denominators only"
  conditions := [.ne (.var "l") (.int 0)] }

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.conditions
      rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.body rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.result
      rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.integrals rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions, rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "j" = j, env "k" = k, env "l" = l, env "m" = m, env
    "n" = n, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined x r :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹) n :=
    ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n
      have hw := hbb.self_of_nhds
      rw [show d + e * t = (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hsa1 : (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ = d + e * t := by
    field_simp
    grind
  have hu3 : ∀ᶠ x in 𝓝 (k + l * t), I.lnDefined (c * P.pow
    ((d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹) n) :=
    ((K.hasDerivAt_comp_div (f := fun x => (d * l + (-(e * k))) * l⁻¹ + e * x * l⁻¹)
      (by
        show P.powDefined ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n
        rw [hsa1]
        exact hbb.self_of_nhds) ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (c * P.pow ((d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹) n)
      rw [hsa1]
      exact hbc.self_of_nhds))
  have hu4 : ∀ᶠ x in 𝓝 (k + l * t), P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹) m :=
    ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m
      have hw := hbd.self_of_nhds
      rw [show i + j * t = (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hsa2 : (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ = i + j * t := by
    field_simp
    grind
  have hu5 : ∀ᶠ x in 𝓝 (k + l * t), I.lnDefined (h * P.pow
    ((i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹) m) :=
    ((K.hasDerivAt_comp_div (f := fun x => (i * l + (-(j * k))) * l⁻¹ + j * x * l⁻¹)
      (by
        show P.powDefined ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m
        rw [hsa2]
        exact hbd.self_of_nhds) ((((hasDerivAt_id' (k + l * t)).const_mul _).mul_const _).const_add
          _)).const_mul _).continuousAt.eventually
      (lc.nhds _ (by
      show I.lnDefined (h * P.pow ((i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹) m)
      rw [hsa2]
      exact hbe.self_of_nhds))
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => k + l * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : (d * l + (-(e * k))) * l⁻¹ + e * (k + l * t) * l⁻¹ = d + e * t := by
    field_simp
    grind
  have ha2 : (i * l + (-(j * k))) * l⁻¹ + j * (k + l * t) * l⁻¹ = i + j * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hba hbb hbc hbd hbe h1
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize I.ln (h * P.pow (i + j * t) m) = ln2 at *
  generalize P.pow (k + l * t) r = W1 at *
  generalize P.pow (d + e * t) n = W2 at *
  generalize P.pow (i + j * t) m = W3 at *
  generalize hz1 : k + l * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : i + j * t = z4 at *
  field_simp

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_real : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions.HoldsForAllExponents .real :=
  rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerateDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

end OSR.Rubi
