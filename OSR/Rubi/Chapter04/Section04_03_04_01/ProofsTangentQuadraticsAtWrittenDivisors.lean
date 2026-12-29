module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_04_01.StatedRules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Quadratic-weight tangent recurrences at the written divisors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction with
  id := "integration.rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):12"
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1)))
      (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.conditions
      rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.body
      rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.result rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env
    "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw2 hw3 hz2
  clear hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_real : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let env : String → ℝ := fun s =>
      if s = "x" ∨ s = "e" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "x" ∨ s = "e" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule012PowerOfLinearInTanTimesQuadraticInTanReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]

def rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors : CalculusRule := { rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction with
  id := "integration.rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.4.1 (a+b tan)^m (A+B tan+C tan^2):13"
  conditions := [.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.app2 .add (.var "m") (.int 1)))
      (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.conditions
      rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.body
      rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.result rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw2 hw3 hz2
  clear hn3 hn4 hn5 hn6 hb20
  grind

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_real : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_real :
    let r := rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let env : String → ℝ := fun s =>
      if s = "x" ∨ s = "e" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  simp only [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.real, PowerExtension.real]

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

theorem rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors
    let env : String → ℂ := fun s =>
      if s = "x" ∨ s = "e" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  simp only [rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReductionWithWrittenDivisors, rubi04_03_04_01Rule013PowerOfLinearInTanTimesQuadraticBinomialInTanReduction, List.mem_cons, forall_eq_or_imp]
  read_rule
  norm_num [FieldInterpretation.complex, PowerExtension.complex]

end OSR.Rubi
