module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_03_01.StatedRules020To033OfLinearInCsc
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.3.1 #28: splitting into two integrals. -/
theorem rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion.conditions
      rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion.body rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion.result
      rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env
    "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.csc_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := fc.csc_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.csc (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.csc (e + f * t)) (m + 1) = P.pow
    (a + b * I.fn UnaryOperation.csc (e + f * t)) m * (a + b * I.fn UnaryOperation.csc (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  simp only [fc.csc_eq] at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) (m + 1) = W1 at *
  generalize P.pow (a + b * (I.sin (e + f * t))⁻¹) m = W2 at *
  generalize P.pow (d * (I.sin (e + f * t))⁻¹) n = W3 at *
  have hsc3 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz2 : a + b * sn1⁻¹ = z2 at *
  have hbd_d : d ≠ 0 := by
    rintro rfl
    simp at hbd0
  have hbd_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbd0
  generalize hw1 : A * b + -(a * B) = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion_holds_real : rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion_holds_complex : rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_03_01Rule028PowerOfLinearInCscTimesCscPowerTimesLinearInCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi
