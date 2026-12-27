module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules024To036OfXPowerByReduction
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules039To060OfXPowerOverSqrtQuadraticBinomialAndGeneralForms
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.WeightedInverseFunction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: integration by parts with a power of `d + e x²`

`(d + e x²)^p` is a locally constant factor times `(1 - c² x²)^p`. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

noncomputable def rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := (H.hasDerivAt_lowering_x_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => (env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + -1 * 1) = X9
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

theorem rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule031XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := (H.hasDerivAt_lowering_x_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => ((-(env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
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

theorem rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads : List HeadSemantics := []

theorem rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.conditions rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.body rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.result rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "m" + 2 * env "p" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-2) (by push_cast; ring : env "m" + -1 * 2 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hy 1 (by push_cast; ring : env "p" + 1 = _)).1
  have p4 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw (-1) (by push_cast; ring : env "n" + -1 * 1 = _)).1
  have p5 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p5
  have p6 := H.powDefined_one_add_mul_sq (env "p" + 1 * 2⁻¹)
  have D := (H.hasDerivAt_lowering_x_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + -1 * 2) (p₁ := env "p" + 1) (p' := env "p" + 1 * 2⁻¹) (n₀ := env "n" + -1 * 1) hx hy hw (by ring) (by ring) rfl (by ring) (by ring)).mul_const ((env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m" + -1 * 1) * P.pow (env "d" + env "e" * v ^ 2) (env "p" + 1) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n") * (env "f" * (env "e" * (env "m" + 2 * env "p" + 1))⁻¹),
    fun v => env "f" ^ 2 * (env "m" + -1 * 1) * (env "c" ^ 2 * (env "m" + 2 * env "p" + 1))⁻¹,
    fun v => ((-(env "b" * env "f" * env "n" * (env "c" * (env "m" + 2 * env "p" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    hasDerivAt_const _ _,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + -1 * 2) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p" + 1) = X5
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X6 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + 1 * 2⁻¹) = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X8
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + -1 * 1) = X9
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

theorem rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads], fun E _ => rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads], fun E _ => rubi05_01_04Rule032XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p4 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_weight_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => (env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 1) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X8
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

theorem rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.heads], fun E _ => rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads : List HeadSemantics := []

theorem rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.conditions rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.body rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.result rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p4 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_weight_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => (env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 1) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n" + 1) = X8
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

theorem rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads], fun E _ => rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy.heads], fun E _ => rubi05_01_04Rule035XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p4 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_weight_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl).mul_const ((-1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => ((-(-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => ((-(env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 1) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X8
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

theorem rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.heads], fun E _ => rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads : List HeadSemantics := []

theorem rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.conditions rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.body rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.result rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : P.powDefined (env "d" + env "e" * t ^ 2) (env "p") := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (L.pow.ne_zero _ _ hy) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx 1 (by push_cast; ring : env "m" + 1 = _)).1
  have p3 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have p4 := H.powDefined_one_add_mul_sq (env "p")
  have E0 := L.alg.ne_zero _ _ p4
  have p5 := H.powDefined_one_add_mul_sq (env "p" + -1 * 1 * 2⁻¹)
  have D := (H.hasDerivAt_raising_weight_exponent (m₁ := env "m" + -1 * 1) (m₂ := env "m" + 1) (p' := env "p" + -1 * 1 * 2⁻¹) (n₁ := env "n" + 1) hx hy hw (by ring) rfl (by ring) rfl).mul_const ((-1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * P.pow (env "d" + env "e" * v ^ 2) (env "p") * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => ((-(-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹),
    fun v => ((-(env "c" * (env "m" + 2 * env "p" + 1) * (env "b" * env "f" * (env "n" + 1))⁻¹))) * (P.pow (env "d" + env "e" * v ^ 2) (env "p") * (P.pow (1 + -1 * env "c" ^ 2 * v ^ 2) (env "p"))⁻¹), _,
    fun v z₁ z₂ => by ring, D,
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _),
    ((H.factor hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize P.pow (env "f" * t) (env "m" + 1) = X3
    generalize P.pow (env "d" + env "e" * t ^ 2) (env "p") = X4
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p") = X5 at E0 ⊢
    generalize P.pow (1 + -1 * env "c" ^ 2 * t ^ 2) (env "p" + -1 * 1 * 2⁻¹) = X6
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") = X7
    generalize P.pow (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n" + 1) = X8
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

theorem rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads], fun E _ => rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy.heads], fun E _ => rubi05_01_04Rule036XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccosReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.conditions rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.body rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.result rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := fun h => Y1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hy).trans h))
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have D := (H.hasDerivAt_raising_weight_exponent_div_root (m₁ := env "m" + -1 * 1) (n₁ := env "n" + 1) hx hy hw (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at Y1 ⊢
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

theorem rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads : List HeadSemantics := []

theorem rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.conditions rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.body rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.result rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arcsin (env "c" * t)) (env "n") := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := fun h => Y1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hy).trans h))
  have H := IsInverseFunctionWeightAt.arcsin L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have D := (H.hasDerivAt_raising_weight_exponent_div_root (m₁ := env "m" + -1 * 1) (n₁ := env "n" + 1) hx hy hw (by ring) rfl).mul_const ((1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arcsin (env "c" * v)) (env "n" + 1) * (1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => (-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹) * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at Y1 ⊢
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

theorem rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ => rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy.heads], fun E _ => rubi05_01_04Rule045XPowerTimesPowerOfLinearInArcsinOverSqrtQuadraticBinomialReductionListCopy_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

noncomputable def rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads : List HeadSemantics := []

theorem rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.conditions rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.body rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.result rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨he, hm, b0, c0⟩ := hc
  have hx : P.powDefined (env "f" * t) (env "m") := by tauto
  have hy : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arccos (env "c" * t)) (env "n") := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 : (env "d" + env "e" * t ^ 2) ≠ 0 := fun h => Y1 (pow_eq_zero_iff two_ne_zero |>.1 ((L.root_sq _ hy).trans h))
  have H := IsInverseFunctionWeightAt.arccos L ic he (hF.mono fun v hv => by tauto) (Y0) (L.pow.ne_zero _ _ hw)
  have f0 : env "f" ≠ 0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hx)
  have d0 := H.d_ne
  have R1 := H.root
  have R0 := H.root_ne_zero
  have K0 : (env "n" + 1) ≠ 0 := hm
  have he1 : env "e" = -1 * env "c" ^ 2 * env "d" := H.scale
  have e0 : env "e" ≠ 0 := he1 ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.2 one_ne_zero) (pow_ne_zero 2 c0)) d0
  have p1 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hx (-1) (by push_cast; ring : env "m" + -1 * 1 = _)).1
  have p2 := (IsInverseFunctionWeightAt.pow_add_int_eq_pow_mul_zpow L hw 1 (by push_cast; ring : env "n" + 1 = _)).1
  have D := (H.hasDerivAt_raising_weight_exponent_div_root (m₁ := env "m" + -1 * 1) (n₁ := env "n" + 1) hx hy hw (by ring) rfl).mul_const ((-1 * (env "b" * env "c" * (env "n" + 1))⁻¹))
  refine ⟨fun v => P.pow (env "f" * v) (env "m") * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹) * P.pow (env "a" + env "b" * I.fn .arccos (env "c" * v)) (env "n" + 1) * (-1 * (env "b" * env "c" * (env "n" + 1))⁻¹),
    fun v => ((-(-1 * env "f" * env "m" * (env "b" * env "c" * (env "n" + 1))⁻¹))) * (I.root (1 + -1 * env "c" ^ 2 * v ^ 2) 2 * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), _,
    fun v z₁ => by ring, D,
    ((H.hasDerivAt_zero_root_ratio_inv hy).const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear D
    beta_reduce
    generalize P.pow (env "f" * t) (env "m") = X1
    generalize P.pow (env "f" * t) (env "m" + -1 * 1) = X2
    generalize I.root (env "d" + env "e" * t ^ 2) 2 = X3 at Y1 ⊢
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

theorem rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction.heads], fun E _ => rubi05_01_04Rule046XPowerTimesPowerOfLinearInArccosOverSqrtQuadraticBinomialReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi
