module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter05.Section05_01_03.ProofsRule006PowerOfLinearInArccosOverSqrtQuadraticBinomialClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_01_03.ProofsRule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_01_03.ProofsRules004To005WithPowersOfQuadraticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_01_03.ProofsRules010To011WithPowersOfQuadraticBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_01_03.ProofsRules012To014WithPowersOfQuadraticBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_01_03.ProofsRules015To016OfQuadraticBinomialPowerByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_01_03.ProofsRules017To029WithPowersOfQuadraticBinomial -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunctionFree

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 - c² x²)^p`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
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
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_lowering_quadratic_exponent_without_x_power (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw (by ring) (by ring) (by ring)
  replace D := D.mul_const ((2 * env "p" + 1)⁻¹)
  refine ⟨fun v => v * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * ((2 * env "p" + 1)⁻¹),
    fun v => (2 * env "d" * env "p" * (2 * env "p" + 1)⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (2 * env "p" + 1)⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X9
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto

theorem rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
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
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (-1) (by push_cast; ring : env "p" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_lowering_quadratic_exponent_without_x_power (p₀ := env "p" + -1 * 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw (by ring) (by ring) (by ring)
  replace D := D.mul_const ((2 * env "p" + 1)⁻¹)
  refine ⟨fun v => v * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * ((2 * env "p" + 1)⁻¹),
    fun v => (2 * env "d" * env "p" * (2 * env "p" + 1)⁻¹),
    fun v => (env "b" * env "c" * env "n" * (2 * env "p" + 1)⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto

theorem rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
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
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_quadratic_exponent_without_x_power (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const (-(2 * env "d" * (env "p" + 1))⁻¹)
  refine ⟨fun v => v * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (-(2 * env "d" * (env "p" + 1))⁻¹),
    fun v => ((2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹),
    fun v => (env "b" * env "c" * env "n" * (2 * (env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X9
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)

theorem rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hp⟩ := hc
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
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy (1) (by push_cast; ring : env "p" + 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have q1 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ q1
  have qa := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have qb := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := H.hasDerivAt_raising_quadratic_exponent_without_x_power (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hy hw rfl (by ring) (by ring)
  replace D := D.mul_const (-(2 * env "d" * (env "p" + 1))⁻¹)
  refine ⟨fun v => v * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (-(2 * env "d" * (env "p" + 1))⁻¹),
    fun v => ((2 * env "p" + 3) * (2 * env "d" * (env "p" + 1))⁻¹),
    fun v => (-(env "b" * env "c" * env "n" * (2 * (env "p" + 1))⁻¹)) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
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
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X4 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
    field_simp
    ring
  all_goals
    repeat' apply And.intro
    all_goals first
      | assumption
      | tauto
      | (simp only [mul_eq_zero, OfNat.ofNat_ne_zero]; tauto)

theorem rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_03Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
