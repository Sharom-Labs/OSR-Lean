module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_complex_neg_three
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real_integer_exponents : rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.Holds .real := by
  apply Section04.rewriting_holds_of_pointwise_eq
  intro env guards t h
  norm_num [rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at h ⊢
  obtain ⟨weight,hs,k,hk,hz⟩ := h
  have prod : env "d" + env "c" * Real.sin (env "e" + env "f" * t) = (env "c" + env "d" * (Real.sin (env "e" + env "f" * t))⁻¹) * Real.sin (env "e" + env "f" * t) := by
    field_simp [hs]
    ring
  have hn := Section04.ne_zero_of_neg_exponent_of_eq_mul hs prod hz
  refine ⟨⟨⟨weight,⟨k,hk,hn⟩⟩,⟨k,hk,fun _ => hs⟩,?_⟩,?_⟩
  · simpa [hk] using zpow_ne_zero k hs
  · simp only [hk]
    exact Section04.mul_zpow_div_zpow_of_eq_mul _ _ _ _ k hs prod

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #92: rewriting as the same integral. -/
theorem rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.conditions
      rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.body rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.result
      rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_real : rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_complex : rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule095TwoPowersOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.2.1 #96: pulling the integer power through. -/
theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions
      rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result
      rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3] with x s0 h1x h3x
      first
        | exact fc.csc_of _ s0
        | exact h3x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x s0)))
        | exact K.int_defined _ _ (by simp [fc.csc_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.csc_eq, *]))
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (c + d * I.fn .csc (e + f * t)) n = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real : rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule101PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.1.2.1 #97: pulling the integer power through. -/
theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.conditions
      rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.body rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.result
      rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.sec_ne _ h
  have z1 : ∀ x, I.cos (e + f * x) ≠ 0 → I.fn .sec (e + f * x) ≠ 0 := by
    intro x c0
    simp [fc.sec_eq, *]
  have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .sec (e + f * x) = (a + b * I.cos (e + f * x)) * I.fn .sec (e + f * x) := by
    intro x c0
    simp only [fc.sec_eq]
    field_simp
    ring
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hc, h1, h3] with x c0 h1x h3x
      first
        | exact fc.sec_of _ c0
        | exact h3x
        | (rw [e1 x c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h1x) (z1 x c0)))
        | exact K.int_defined _ _ (by simp [fc.sec_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.sec_eq, *]))
  have c0 := hc.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t c0]
  generalize P.pow (c + d * I.fn .sec (e + f * t)) n = W at *
  generalize a + b * I.cos (e + f * t) = B1 at *
  clear h
  simp only [fc.sec_eq] at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow]
  field_simp

theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_real : rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_complex : rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule102PowerOfLinearInCosTimesPowerOfLinearInSecRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #100: rewriting as another integral. -/
theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (csc : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body
      rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hb1, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => csc _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      c + d * I.fn .csc z = (d + c * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  refine ⟨⟨⟨hb1, (hb3.and hs).mono fun x h => K.int_defined _ k
      (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, hs.mono fun x h => K.int_defined _ k h,
    hs.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)⟩, fun Φ h1 => ?_⟩
  refine h1.congr_deriv ?_
  rw [e1 _ hs.self_of_nhds]
  simp only [K.pow_int, mul_zpow, inv_zpow]
  ring

theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real : rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule100PowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

end

end OSR.Rubi
