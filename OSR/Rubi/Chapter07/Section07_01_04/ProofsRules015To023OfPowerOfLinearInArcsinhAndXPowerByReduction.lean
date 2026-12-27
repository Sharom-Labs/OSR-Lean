module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 + c² x²)^p`, and the power of `a + b arcsinh(c x)` rises or falls. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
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
  have D := H.hasDerivAt_raising_quadratic_exponent (m₁ := env "m" + 1) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl (by ring) (by ring)
  replace D := D.mul_const (-(2 * env "d" * env "f" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (-(2 * env "d" * env "f" * (env "p" + 1))⁻¹),
    fun v => ((env "m" + 2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹),
    fun v => (env "b" * env "c" * env "n" * (2 * env "f" * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule015XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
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
  have D := H.hasDerivAt_lowering_x_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)
  replace D := D.mul_const (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => (-(env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹)),
    fun v => (-(env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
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
  have D := H.hasDerivAt_lowering_x_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)
  replace D := D.mul_const (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => (-(env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹)),
    fun v => (-(env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule016XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hn, b0, c0⟩ := hc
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
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_weight_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl
  rw [hz, mul_zero, zero_mul, zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hn, b0, c0⟩ := hc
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
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_weight_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl
  rw [hz, mul_zero, zero_mul, zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hn, b0, c0⟩ := hc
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
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_weight_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => (-(env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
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

theorem rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.heads], fun E _ => rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.conditions rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.body rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.result rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hn, b0, c0⟩ := hc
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
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_weight_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => (-(env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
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

theorem rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy.heads], fun E _ => rubi07_01_04Rule018XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

theorem rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.conditions rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.body rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.result rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hn, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := fun h => Y1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hy).trans h))
  have H := IsInverseFunctionWeightAt.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have hy2 := (H.hasLogarithmicDerivativeAt_root_quadratic hy).1
  have D := H.hasDerivAt_raising_weight_exponent_div_root (m₁ := env "m" + -1 * 1) (n₁ := env "n" + 1) hx hy hw (by ring) rfl
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * (I.root (1 + env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹)) * (I.root (1 + env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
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

theorem rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

theorem rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.conditions rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.body rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.result rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hn, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsinh (env "c" * t)) (env "n") := by tauto
  have hN : I.fnDefined .arcsinh (env "c" * t) := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := fun h => Y1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hy).trans h))
  have H := IsInverseFunctionWeightAt.arcsinh L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he ▸ mul_ne_zero (pow_ne_zero 2 h) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (1) (by push_cast; ring : env "n" + 1 = _)).1
  have hy2 := (H.hasLogarithmicDerivativeAt_root_quadratic hy).1
  have D := H.hasDerivAt_raising_weight_exponent_div_root (m₁ := env "m" + -1 * 1) (n₁ := env "n" + 1) hx hy hw (by ring) rfl
  replace D := D.mul_const ((env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * (I.root (1 + env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arcsinh (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹)) * (I.root (1 + env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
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

theorem rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ => rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ => rubi07_01_04Rule023XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
