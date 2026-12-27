module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules024To036OfXPowerByReduction
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: integration by parts that raises a power of the integrand

`(d + e x²)^p` is a locally constant factor times `(1 - c² x²)^p`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsin L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  replace e0 := e0 c0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_quadratic_exponent_linear_x (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X9
    simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)

theorem rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp, c0⟩ := hc
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arccos L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  replace e0 := e0 c0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_quadratic_exponent_linear_x (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const ((2 * env "e" * (env "p" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * ((2 * env "e" * (env "p" + 1))⁻¹),
    fun v => (-(env "b" * env "n" * (2 * env "c" * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X1
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X2
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + -1 * 1) = X3
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
    simp only [he1]
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)

theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule004XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsin L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_x_exponent (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  rw [show -1 * env "c" ^ 2 * env "d" * (env "m" + 2 * env "p" + 3) = 0 by rw [hz, mul_zero], zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X14
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule007XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hm⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arccos L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (1) (by push_cast; ring : env "m" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_x_exponent (m₁ := env "m" + 1) (m₂ := env "m" + 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw rfl rfl rfl (by ring) (by ring)
  rw [show -1 * env "c" ^ 2 * env "d" * (env "m" + 2 * env "p" + 3) = 0 by rw [hz, mul_zero], zero_mul, zero_mul, add_zero] at D
  replace D := D.mul_const ((env "d" * env "f" * (env "m" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * ((env "d" * env "f" * (env "m" + 1))⁻¹),
    fun v => (env "b" * env "c" * env "n" * (env "f" * (env "m" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X14
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hn, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arcsin L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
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
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * ((env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-(env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X14
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule033XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hz, hn, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have hN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (env "c" * v) := hF.mono fun v hv => by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := L.pow.ne_zero _ _ hy
  have H := IsInverseFunctionWeightAt.arccos L ic he hN Y0 (L.pow.ne_zero _ _ hw)
  have d0 := H.d_ne
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have R1 := H.root
  have R0 := H.root_ne_zero
  have Q0 := H.ne
  have e0 : env "c" ≠ 0 → env "e" ≠ 0 := fun h => he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 h)) d0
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
  replace D := D.mul_const (-(env "b" * env "c" * (env "n" + 1))⁻¹)
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-(env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X9 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X10
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X11
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X12
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X13
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X14
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero]; tauto)

theorem rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule034XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
