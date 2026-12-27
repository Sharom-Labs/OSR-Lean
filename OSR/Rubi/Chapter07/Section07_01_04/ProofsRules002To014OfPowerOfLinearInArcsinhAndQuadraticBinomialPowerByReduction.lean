module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 + c² x²)^p`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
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
  replace e0 := e0 c0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_quadratic_exponent_linear_x (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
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
  replace e0 := e0 c0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_quadratic_exponent_linear_x (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)
      | (simp only [mul_eq_zero, pow_eq_zero_iff (two_ne_zero : (2 : ℕ) ≠ 0)]; tauto)

theorem rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule002XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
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
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_x_exponent (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  rw [show env "c" ^ 2 * env "d" * (env "m" + 2 * env "p" + 3) = 0 by linear_combination env "c" * env "d" * hz, zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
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

theorem rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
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
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_x_exponent (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  rw [show env "c" ^ 2 * env "d" * (env "m" + 2 * env "p" + 3) = 0 by linear_combination env "c" * env "d" * hz, zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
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

theorem rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule004XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, hd⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := by
    rw [he, show env "d" + env "c" ^ 2 * env "d" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) by ring]
    exact mul_ne_zero hd (ic.arcsinh_root _ hN).2
  have H := IsInverseFunctionWeightAt.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have hy2 := (H.hasLogarithmicDerivativeAt_root_quadratic hy).1
  have D := H.hasDerivAt_lowering_quadratic_root (m₁ := env "m" + 1) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 2))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * I.root (env "d" + env "e" * v ^ 2) 2 * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2))⁻¹)) * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + env "c" ^ 2 * v ^ 2) 2)⁻¹),
    fun v => ((env "m" + 2)⁻¹) * (I.root (env "d" + env "e" * v ^ 2) 2 * (I.root (1 + env "c" ^ 2 * v ^ 2) 2)⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio hy).const_mul _).congr_deriv (mul_zero _),
    ((H.hasDerivAt_zero_root_ratio hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X6 at hy2 ⊢
    generalize I.root (1 + env "c" ^ 2 * t ^ 2) 2 = X7 at R0 ⊢
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X9
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X10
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

theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule010XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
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
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (2) (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_x_lowering_quadratic_exponent (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl (by ring) (by ring) (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 1))⁻¹),
    fun v => (-(2 * env "e" * env "p" * (env "f" ^ 2 * (env "m" + 1))⁻¹)),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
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

theorem rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule011XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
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
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_lowering_quadratic_exponent (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => (2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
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

theorem rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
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
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_lowering_quadratic_exponent (m₁ := env "m" + 1) (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl (by ring) (by ring) (by ring)
  replace D := D.mul_const ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "f" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => (2 * env "d" * env "p" * (env "m" + 2 * env "p" + 1)⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 2 * env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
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

theorem rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule012XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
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
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (2) (by push_cast; ring : env "m" + 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_x_exponent (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (-(env "c" ^ 2 * (env "m" + 2 * env "p" + 3) * (env "f" ^ 2 * (env "m" + 1))⁻¹)),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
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

theorem rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule013XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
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
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  replace e0 := e0 c0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_lowering_x_raising_quadratic_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)
  replace D := D.mul_const (env "f" * (2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹)),
    fun v => (-(env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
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

theorem rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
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
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  replace e0 := e0 c0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_lowering_x_raising_quadratic_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)
  replace D := D.mul_const (env "f" * (2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (env "f" * (2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "f" ^ 2 * (env "m" + -1 * 1) * (2 * env "e" * (env "p" + 1))⁻¹)),
    fun v => (-(env "b" * env "f" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 2) = X3
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X4
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X5
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X6
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X7
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X8
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n" + -1 * 1) = X14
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

theorem rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule014XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
