module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule037SinPowerTimesPowerOfLinearInCosAndSinExpansion
public import OSR.Rubi.Chapter04.Section04_01_05.ProofsRule038CosPowerTimesPowerOfLinearInCosAndSinExpansion
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #37: keep only the denominators of the written formula. -/
def rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate with
    id := "integration.rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors"
    conditions := [.ne (.pow (.var "a") (.int 2)) (.int 0)] }

theorem rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.conditions
      rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.body rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.result
      rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors, rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn2 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).fun_add
    (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (I.sin (c + d * t)) (m + 2) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.sin (c + d * t)) (m + 1) = P.pow (I.sin (c + d * t)) m * (I.sin (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.sin (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.sin (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.sin (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind


theorem rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_real : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_complex : rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule037SinPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


/-- #38: keep only the denominators of the written formula. -/
def rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate with
    id := "integration.rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors"
    conditions := [.ne (.pow (.var "b") (.int 2)) (.int 0)] }

theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.conditions
      rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.body rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.result
      rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors, rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn2 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 2) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (c + d * x)) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 1) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.cos (c + d * x) + b * I.sin (c + d * x)) (n + 2) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 h3 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).fun_add
    (h3.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = P.pow
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n *
    (a * I.cos (c + d * t) + b * I.sin (c + d * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb20 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (I.cos (c + d * t)) (m + 2) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 2 (by push_cast; ring)
  have hp4 : P.pow (I.cos (c + d * t)) (m + 1) = P.pow (I.cos (c + d * t)) m * (I.cos (c + d * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hb1 hb2 hd1 hd2 hd3 hd4 h1 h2 h3 hp1 hp2 hp3 hp4
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 1) = W1 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) (n + 2) = W2 at *
  generalize P.pow (a * I.cos (c + d * t) + b * I.sin (c + d * t)) n = W3 at *
  generalize P.pow (I.cos (c + d * t)) (m + 2) = W4 at *
  generalize P.pow (I.cos (c + d * t)) (m + 1) = W5 at *
  generalize P.pow (I.cos (c + d * t)) m = W6 at *
  have hsc6 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize hz2 : a * cs1 + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  field_simp
  subst hw1 hz2
  grind


theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_real : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_complex : rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_05Rule038CosPowerTimesPowerOfLinearInCosAndSinExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi
