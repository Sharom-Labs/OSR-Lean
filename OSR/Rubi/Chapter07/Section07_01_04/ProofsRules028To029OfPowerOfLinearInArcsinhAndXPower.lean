module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.4 #24: rewriting as another integral. -/
theorem rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions
      rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result
      rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hn1, hi1, ho1, hi2, hi3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .real :=
  rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_04Rule028XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.1.4 #25: rewriting as the same integral. -/
theorem rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.conditions
      rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.body rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.result
      rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_real : rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .real :=
  rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_complex : rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_04Rule029XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
