module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 - c² x²)^p`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p2 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p2
  have p3 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_weight_exponent_without_x_power (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hy hw (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (env "c" * (2 * env "p" + 1) * (env "b" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X2 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X3
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X5
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_03Rule021QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p2 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p2
  have p3 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_weight_exponent_without_x_power (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hy hw (by ring) rfl).mul_const ((-1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => ((-(env "c" * (2 * env "p" + 1) * (env "b" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X2 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X3
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X5
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads : List HeadSemantics := []

theorem rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.conditions rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.body rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.result rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p2 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p2
  have p3 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_weight_exponent_without_x_power (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hy hw (by ring) rfl).mul_const ((-1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => ((-(env "c" * (2 * env "p" + 1) * (env "b" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X2 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X3
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X5
    try simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads], fun E _ => rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads], fun E _ => rubi05_01_03Rule022QuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
