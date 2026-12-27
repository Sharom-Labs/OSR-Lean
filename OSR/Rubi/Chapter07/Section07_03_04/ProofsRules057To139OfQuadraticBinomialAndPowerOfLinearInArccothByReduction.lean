module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules057To067WithPowersOfLinearInArccothOrArctanh
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules128To149WithLogarithmsAndGeneralForms
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.CutThinQuadratic
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: integration by parts with a power of `a + b arctanh(c x)` or `a + b arccoth(c x)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01.conditions rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01.result rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, c0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  have g1 : ¬1 + -1 * env "c" * t = 0 := fun h => g4 (by linear_combination (1 + env "c" * t) * h)
  have e0 : ¬env "e" = 0 := by rw [he]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k0 : ¬env "b" * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero b0 e0) p1
  have k1 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  refine ⟨_, fun _ => 1 * (env "c" * env "d")⁻¹, _, fun v z => by ring, w3.mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") = N
  rw [eU, he]
  have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + -1 * env "c" * t) * (1 + env "c" * t) := by ring
  rw [g5] at g4 ⊢
  have g6 := right_ne_zero_of_mul g4
  field_simp
  ring

theorem rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.conditions rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.body rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.result rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, c0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  have g1 : ¬1 + -1 * env "c" * t = 0 := fun h => g4 (by linear_combination (1 + env "c" * t) * h)
  have e0 : ¬env "e" = 0 := by rw [he]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k0 : ¬env "b" * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero b0 e0) p1
  have k1 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  refine ⟨_, fun _ => 1 * (env "c" * env "d")⁻¹, _, fun v z => by ring, w3.mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") = N
  rw [eU, he]
  have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + -1 * env "c" * t) * (1 + env "c" * t) := by ring
  rw [g5] at g4 ⊢
  have g6 := right_ne_zero_of_mul g4
  field_simp
  ring

theorem rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.heads rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.heads], fun E _ => rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.heads rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.heads], fun E _ => rubi07_03_04Rule057XTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01.conditions rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01.result rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  have g1 : ¬1 + -1 * env "c" * t = 0 := fun h => g4 (by linear_combination (1 + env "c" * t) * h)
  have e0 : ¬env "e" = 0 := by rw [he]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k0 : ¬env "b" * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero b0 e0) p1
  have k1 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  refine ⟨_, fun _ => 1 * (env "c" * env "d")⁻¹, _, fun v z => by ring, w3.mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  rw [eU, he]
  have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + -1 * env "c" * t) * (1 + env "c" * t) := by ring
  rw [g5] at g4 ⊢
  have g6 := right_ne_zero_of_mul g4
  field_simp
  ring

theorem rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.conditions rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.body rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.result rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  have g1 : ¬1 + -1 * env "c" * t = 0 := fun h => g4 (by linear_combination (1 + env "c" * t) * h)
  have e0 : ¬env "e" = 0 := by rw [he]; exact neg_ne_zero.2 (mul_ne_zero (pow_ne_zero 2 c0) d0)
  have k0 : ¬env "b" * env "e" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero b0 e0) p1
  have k1 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  refine ⟨_, fun _ => 1 * (env "c" * env "d")⁻¹, _, fun v z => by ring, w3.mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  rw [eU, he]
  have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + -1 * env "c" * t) * (1 + env "c" * t) := by ring
  rw [g5] at g4 ⊢
  have g6 := right_ne_zero_of_mul g4
  field_simp
  ring

theorem rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.heads rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.heads], fun E _ => rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.heads rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.heads], fun E _ => rubi07_03_04Rule058XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- `RUBI`'s rule with the other sign of its first term. -/
def rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected : CalculusRule := {rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction with
  id := rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.id ++ "Corrected"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))}

/-- The heads `rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected` uses. -/
def rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.heads : List HeadSemantics := []

theorem rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.conditions rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.body rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.result rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected, rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  have k0 : ¬env "b" * env "c" * env "d" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * 1 * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring,
    ((hasDerivAt_id' t).fun_mul w3).mul_const (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + 1) = M
  rw [eU]
  field_simp
  ring

theorem rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.heads rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.heads], fun E _ => rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.heads rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected.heads], fun E _ => rubi07_03_04Rule060XTimesPowerOfLinearInArccothOverQuadraticBinomialReductionCorrected_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.conditions rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.body rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.result rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, -⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  obtain ⟨l1, l2⟩ := hasDerivAt_ln_affine lc hl
  have k0 : ¬env "b" * env "c" * env "d" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring,
    (w3.fun_mul l2).mul_const (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + 1) = M
  rw [eU]
  field_simp
  ring

theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads], fun E _ => rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01 .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01.heads])
    (fun E _ env hc t hF => frequently_linear_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01] at hc
      read_rule at hc
      exact hc.2.2.2) hF)
    fun E _ => rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReductionCopyFrom07_03_01_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.conditions rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.body rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.result rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', p1, b0, -⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  have hl : I.lnDefined (env "f" + env "g" * t) := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  obtain ⟨l1, l2⟩ := hasDerivAt_ln_affine lc hl
  have k0 : ¬env "b" * env "c" * env "d" * (env "p" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) p1
  refine ⟨_, fun _ => -1 * env "g" * (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, _, fun v z => by ring,
    (w3.fun_mul l2).mul_const (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + 1) = M
  rw [eU]
  field_simp
  ring

theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.heads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.heads], fun E _ => rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cut of the logarithm, over ℂ. -/
theorem rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.heads rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction.heads])
    (fun E _ env hc t hF => frequently_linear_off_branch_cut (by decide) (by
      have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
      simp only [rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction] at hc
      read_rule at hc
      exact hc.2.2.2) hF)
    fun E _ => rubi07_03_04Rule128PowerOfLinearInArccothTimesLogOfLinearOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (LogDerivativeLaws.complex_away_from_log_cut E)

/-- Over ℝ the two inverse functions have no value at the same point. -/
theorem rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.conditions rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.body rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.result rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', m1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  have hS : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hν := (hasDerivAt_arccoth_scale ic q0 hS).2
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "m") := by tauto
  have hQ : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hν (a := env "a") (b := env "b") hP
  obtain ⟨v1, v2, v3, v4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hQ
  have k0 : ¬env "b" * env "c" * env "d" * (env "m" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) m1
  refine ⟨_, fun _ => -1 * env "p" * (env "m" + 1)⁻¹, _, fun v z => by ring,
    (w3.fun_mul v4).mul_const (env "b" * env "c" * env "d" * (env "m" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "m") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "m" + 1) = M
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p") = N'
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M'
  rw [eU]
  field_simp
  ring

theorem rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.heads rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction.heads], fun E _ => rubi07_03_04Rule138PowerOfLinearInArccothTimesPowerOfLinearInArctanhOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Over ℝ the two inverse functions have no value at the same point. -/
theorem rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_of_laws (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.conditions rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.body rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.result rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨he', m1, b0⟩ := hc
  have hT : I.fnDefined .arctanh (env "c" * t) := by tauto
  have hS : I.fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
  have q0 : ¬env "c" * t = 0 := by tauto
  have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
  obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
  have hν := (hasDerivAt_arccoth_scale ic q0 hS).2
  have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + -1 * env "c" ^ 2 * t ^ 2) := by rw [he]; ring
  have hU : ¬env "d" + env "e" * t ^ 2 = 0 := by tauto
  have d0 : ¬env "d" = 0 := fun h => hU (by rw [eU, h]; ring)
  have hP : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "m") := by tauto
  have hQ : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
  obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hθ (a := env "a") (b := env "b") hP
  obtain ⟨v1, v2, v3, v4⟩ := hasDerivAt_linear_comp_pow_add_one_and_pow L hν (a := env "a") (b := env "b") hQ
  have k0 : ¬env "b" * env "c" * env "d" * (env "m" + 1) = 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero b0 c0) d0) m1
  refine ⟨_, fun _ => -1 * env "p" * (env "m" + 1)⁻¹, _, fun v z => by ring,
    (w3.fun_mul v4).mul_const (env "b" * env "c" * env "d" * (env "m" + 1))⁻¹, hasDerivAt_const _ _, ?_⟩
  refine ⟨by tauto, by tauto, ?_⟩
  beta_reduce
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "m") = N
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)) (env "m" + 1) = M
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p") = N'
  generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M'
  rw [eU]
  field_simp
  ring

theorem rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.heads rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction.heads], fun E _ => rubi07_03_04Rule139PowerOfLinearInArctanhTimesPowerOfLinearInArccothOverQuadraticBinomialReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end OSR.Rubi
