module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules002To017
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter07.Section07_01_03.ProofsRules003To015OfPowerOfLinearInArcsinh -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.3: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 + c² x²)^p`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_lowering_quadratic_exponent_without_x_power (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw (by ring) (by ring) (by ring)
  replace D := D.mul_const ((2 * env "p" + 1)⁻¹)
  refine ⟨fun v => v * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((2 * env "p" + 1)⁻¹),
    fun v => (2 * env "d" * env "p" * (2 * env "p" + 1)⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (2 * env "p" + 1)⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.heads : List HeadSemantics := []

theorem rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.conditions rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.body rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.result rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have he := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (3 * 2⁻¹) := by
    have := fun n : ℤ => three_halves_ne_cast (𝕜 := 𝕜) n
    tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have hy1 : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := L.root_of_half _ (3 * 2⁻¹) 2 hy (by norm_num)
  have hy2 := (H.hasLogarithmicDerivativeAt_root_quadratic hy1).1
  have D := H.hasDerivAt_mul_weight_pow_div_root_quadratic (n₀ := env "n" + -1 * 1) hy hw (by ring)
  replace D := D.mul_const ((env "d")⁻¹)
  refine ⟨fun v => v * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹ * ((env "d")⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "d")⁻¹)) * (I.root (1 + env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio_inv hy1).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X1 at hy2 ⊢
    generalize I.root (1 + env "c" ^ 2 * t ^ 2) 2 = X2 at R0 ⊢
    generalize P.pow (env "d" + env "e" * t ^ 2) (3 * 2⁻¹) = X3
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X4
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X5
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X6
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.heads rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.heads], fun E _ => rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.heads rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction.heads], fun E _ => rubi07_01_03Rule007PowerOfLinearInArcsinhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_quadratic_exponent_without_x_power (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const (-(2 * env "d" * (env "p" + 1))⁻¹)
  refine ⟨fun v => v * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (-(2 * env "d" * (env "p" + 1))⁻¹),
    fun v => ((2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹),
    fun v => (env "b" * env "c" * env "n" * (2 * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hn, b0, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_weight_exponent_without_x_power (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hy hw (by ring) rfl
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => I.root (1 + env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "c" * (2 * env "p" + 1) * (env "b" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hn, b0, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_weight_exponent_without_x_power (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hy hw (by ring) rfl
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => I.root (1 + env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "c" * (2 * env "p" + 1) * (env "b" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X9
    try simp only [he]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
