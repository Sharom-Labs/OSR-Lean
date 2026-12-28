module

public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules003To022
public import OSR.Rubi.Chapter04.Section04_01_12.ProofsRules077To096
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Substitution into a trigonometric power without an order selector -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The substitution uses the same trigonometric power on both sides. -/
def rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate with
  id := "integration.rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:11"
  conditions := [.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.app2 .mul (.var "n") (.var "f")) (.int 0)] }

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.conditions
      rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.body rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.result
      rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.integrals rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, hn2, hn3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined (a + b * I.sin (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.sin _) (((hasDerivAt_id'
      (P.pow (e + f * t) n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow (e + f * v) n) h1
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hb1 hb2 h1
  generalize P.pow (a + b * I.sin (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (e + f * t) n = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * sn1 = z2 at *
  field_simp

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_real : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_complex : rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then -1 else if s ∈ (["a", "e", "f", "g", "h", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then -1 else if s ∈ (["a", "e", "f", "g", "h", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule011PowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- The substitution uses the same trigonometric power on both sides. -/
def rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate with
  id := "integration.rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:12"
  conditions := [.int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.app2 .mul (.var "n") (.var "f")) (.int 0)] }

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.conditions
      rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.body rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.result
      rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.integrals rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨⟨hn1, hri1⟩, hn2, hn3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hrt := PowerAlgebraLaws.defined_and_pow_pow_inv_sub_one K al hb1.self_of_nhds (by tauto : ¬n = 0) hri1
    (show n⁻¹ + (-1) = n⁻¹ + -1 by ring)
  have hrt0 := al.ne_zero _ _ hb1.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow (e + f * t) n), P.powDefined (a + b * I.cos (c + d * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * x) (fc.cos _) (((hasDerivAt_id'
      (P.pow (e + f * t) n)).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb2.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow (e + f * v) n) h1
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  clear hu1 hu2 hb1 hb2 h1
  generalize P.pow (a + b * I.cos (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (e + f * t) n = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz2 : a + b * cs1 = z2 at *
  field_simp

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_real : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_complex : rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then -1 else if s ∈ (["a", "e", "f", "g", "h", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then -1 else if s ∈ (["a", "e", "f", "g", "h", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule012PowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- The substitution uses the same trigonometric power on both sides. -/
def rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate with
  id := "integration.rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:75"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.conditions
      rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.body rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.result
      rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.integrals rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (h * x * f⁻¹) m :=
    (((hasDerivAt_id' (e + f * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (h * (e + f * t) * f⁻¹) m
      have hw := hb1.self_of_nhds
      rw [show g + h * t = h * (e + f * t) * f⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined x n :=
    K.defined_nhds _ _ hb2.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (a + b * I.sin (c + d * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * P.pow x n) (fc.sin _)
      (((K.hasDerivAt_comp_div (f := fun x => x) hb2.self_of_nhds
      (hasDerivAt_id' (e + f * t))).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => e + f * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : h * (e + f * t) * f⁻¹ = g + h * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  generalize P.pow (a + b * I.sin (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (g + h * t) m = W2 at *
  generalize P.pow (e + f * t) n = W3 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * sn1 = z3 at *
  field_simp

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_real : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_complex : rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then -1 else if s ∈ (["a", "e", "f", "g", "h", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then -1 else if s ∈ (["a", "e", "f", "g", "h", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule087LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

/-- The substitution uses the same trigonometric power on both sides. -/
def rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors : CalculusRule := { rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate with
  id := "integration.rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.12 (e x)^m (a+b sin(c+d x^n))^p:76"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.conditions
      rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.body rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.result
      rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.integrals rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.substs := by
  intro env hcs t hF
  simp [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (h * x * f⁻¹) m :=
    (((hasDerivAt_id' (e + f * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (h * (e + f * t) * f⁻¹) m
      have hw := hb1.self_of_nhds
      rw [show g + h * t = h * (e + f * t) * f⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined x n :=
    K.defined_nhds _ _ hb2.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (e + f * t), P.powDefined (a + b * I.cos (c + d * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c + d * P.pow x n) (fc.cos _)
      (((K.hasDerivAt_comp_div (f := fun x => x) hb2.self_of_nhds
      (hasDerivAt_id' (e + f * t))).const_mul _).const_add _)).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hb3.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => e + f * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : h * (e + f * t) * f⁻¹ = g + h * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hb1 hb2 hb3 h1
  generalize P.pow (a + b * I.cos (c + d * P.pow (e + f * t) n)) p = W1 at *
  have hsc1 := fc.sq (c + d * P.pow (e + f * t) n)
  generalize I.sin (c + d * P.pow (e + f * t) n) = sn1 at *
  generalize I.cos (c + d * P.pow (e + f * t) n) = cs1 at *
  generalize P.pow (g + h * t) m = W2 at *
  generalize P.pow (e + f * t) n = W3 at *
  generalize hz1 : g + h * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hz3 : a + b * cs1 = z3 at *
  field_simp

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_real : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_off_all_cuts : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_complex : rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_holds_off_all_cuts

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_instance_real :
    let r := rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun s => if s = "p" then -1 else if s ∈ (["a", "e", "f", "g", "h", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.real
  norm_num [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

theorem rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "p" then -1 else if s ∈ (["a", "e", "f", "g", "h", "n"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionWithWrittenDivisors, rubi04_01_12Rule088LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, K.pow_neg_one, intValue?_eq_some_iff, Complex.one_mem_slitPlane]

end OSR.Rubi
