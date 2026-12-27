module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Release #48: at `a = c = 0`, `b = d = m = 1`, `n = -1`, `p = 3/2` and `x = 1` the integrand
`x x^(-1) (x^2)^(3/2)` is defined, but the result contains `0^(-1)`. -/
theorem rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_not_holds_real : ¬rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real]
    refine ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Real.rpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < x := lt_mem_nhds (by norm_num)
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h0.mono fun x h => Or.inl (pow_pos h 2)⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℝ → ℝ, ∀ i ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals,
      HasDerivAt (Φ i.1) (evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" 1)
      ((rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.real, FieldInterpretation.real,
    Function.update] at hG

/-- The same constants over `ℂ`. -/
theorem rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_not_holds_complex : ¬rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    refine ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
      (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h1.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals,
      HasDerivAt (Φ i.1)
        (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 1)
      ((rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h env hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hG

theorem rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting_not_holds_with_principal_values : ¬rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.HoldsWithPrincipalValues .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "a" then 0 else if s = "c" then 0 else
    if s = "n" then -1 else if s = "p" then 3 / 2 else 1
  have hcs : ∀ c ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    refine ⟨⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩, ⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩,
      ⟨1, (intValue?_eq_some_iff _ _).2 ?_⟩, ?_⟩ <;>
      norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body := by
    simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex,
      Function.update]
    have h0 : ∀ᶠ x in 𝓝 (1 : ℂ), x ∈ Complex.slitPlane :=
      Complex.isOpen_slitPlane.mem_nhds (by simp)
    have h1 : ∀ᶠ x in 𝓝 (1 : ℂ), x ^ 2 ∈ Complex.slitPlane :=
      (continuous_pow 2).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
    exact ⟨⟨h0.mono fun x h => Or.inl h, h0.mono fun x h => Or.inl h⟩,
      h0.mono fun x h => Or.inr (Or.inl h), h1.mono fun x h => Or.inl h⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : String → ℂ → ℂ, ∀ i ∈ rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals,
      HasDerivAt (Φ i.1)
        (evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 1) i.2) 1 := by
    refine ⟨fun _ v => evalWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" 1)
      ((rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.integrals.map Prod.snd).headD (.int 0)) * v, fun i hi => ?_⟩
    obtain rfl := List.mem_singleton.1 hi
    exact ((hasDerivAt_id' _).const_mul _).congr_deriv (mul_one _)
  have hG := ((h.reduction_at rfl env (by constants_off_cuts [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, env]) hcs 1 hF).2 Φ hΦ).1.self_of_nhds
  simp [rubi01_01_02_08Rule048XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, env, PowerExtension.complex, FieldInterpretation.complex,
    Function.update] at hG

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, Ho1, hq2, H1, H2, H3, H4, H5⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain rfl : p = ((-1) * 2 * (k2 : 𝕜) - 3) / 2 := by linear_combination hq2
  obtain ⟨⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k2 : 𝕜)) (r := (c + d
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (-k2 - 1) H8 (by push_cast; ring)
  have hz1 : b ^ (-k2 - 2) = (b ^ k2)⁻¹
      * (b ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) H4 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : -c + d * x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-c + d * x) * (b * (c + d
        * x) / d ^ 2) by (field_simp; ring), h, zero_mul])
  have hz2 : (-c + d * x) ^ (-k2 - 2) = ((-c + d * x) ^ k2)⁻¹ * ((-c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-2) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hz3 : (c + d * x) ^ (-k2 - 2) = ((c + d * x) ^ k2)⁻¹ * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H7) (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz4 : d ^ (2 * k2 + 4) = (d ^ k2) ^ 2
      * d ^ 4 := zpow_eq_of_exponent_shift (n := k2) H2 2 4 (by ring) (by simp only [zpow_ofNat])
  have hb1 : (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) ^ (-k2 - 2) = (b ^ k2)⁻¹ * (b ^ 2)⁻¹ * (((-c + d
      * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹ * ((c + d * x) ^ 2)⁻¹)
      * ((d ^ k2) ^ 2 * d ^ 4) := by
    rw [show -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = b * (-c + d * x) * (c + d * x)
        * d ^ (-2 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow, mul_zpow, ← zpow_mul d,
        show (-2 : ℤ) * (-k2 - 2) = 2 * k2 + 4 by ring, hz1, hz2, hz3, hz4]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := -(b * c ^ 2) / d ^ 2 + b * x ^ 2) (e := ((-1) * 2
      * (k2 : 𝕜) - 3) / 2) (r := I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 * ((b ^ k2)⁻¹
      * (b ^ 2)⁻¹ * (((-c + d * x) ^ k2)⁻¹ * ((-c + d * x) ^ 2)⁻¹) * (((c + d * x) ^ k2)⁻¹
      * ((c + d * x) ^ 2)⁻¹) * ((d ^ k2) ^ 2 * d ^ 4))) (-k2 - 2) H8
      (by push_cast; ring) (by rw [hb1])
  have hz5 : (-1 : 𝕜) ^ (k1 - k2 - 2) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * ((-1 : 𝕜) ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz6 : c ^ (k1 - k2 - 2) = c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 2) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * ((-1 : 𝕜) ^ 2)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * (c ^ 2)⁻¹)) (k1 - k2 - 2) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz5, hz6])
  have hz7 : d ^ (-k1 + 2 * k2 + 3) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 3 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 (-1) 2 3 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 3) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 3) (-k1 + 2 * k2 + 3) (H2)
      (by push_cast; ring) (hz7)
  have hz8 : (2 : 𝕜) ^ (k2 + 1) = (2 : 𝕜) ^ k2
      * (2 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := 2) (e := (k2 : 𝕜) + 1) (r := (2 : 𝕜) ^ k2
      * (2 : 𝕜)) (k2 + 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz8])
  have hz9 : b ^ (k2 + 2) = b ^ k2
      * b ^ 2 := zpow_eq_of_exponent_shift (n := k2) H4 1 2 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 2) (r := b ^ k2 * b ^ 2) (k2 + 2) (H4)
      (by push_cast; ring) (hz9)
  have hz10 : d ^ (-k1 + 2 * k2 + 2) = (d ^ k1)⁻¹ * (d ^ k2) ^ 2
      * d ^ 2 := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H2 (-1) 2 2 (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (k2 : 𝕜) + -1 * (k1 : 𝕜) + 2) (r := (d ^ k1)⁻¹
      * (d ^ k2) ^ 2 * d ^ 2) (-k1 + 2 * k2 + 2) (H2)
      (by push_cast; ring) (hz10)
  have hz11 : b ^ (k2 + 1) = b ^ k2
      * b := zpow_eq_of_exponent_shift (n := k2) H4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp9 := L.pow_eq_of_zpow_eq (v := b) (e := (k2 : 𝕜) + 1) (r := b ^ k2 * b) (k2 + 1) (H4)
      (by push_cast; ring) (hz11)
  have hz12 : (2 : 𝕜) ^ (-k2 - 1) = ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.pow_eq_of_zpow_eq (v := 2) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((2 : 𝕜) ^ k2)⁻¹
      * (2 : 𝕜)⁻¹) (-k2 - 1) (by norm_num)
      (by push_cast; ring) (by
      rw [show 2 = (2 : 𝕜) by ring, hz12])
  have hz13 : (-1 : 𝕜) ^ (k1 - k2 - 1) = (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) (by norm_num) 1 (-1) (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hz14 : c ^ (k1 - k2 - 1) = c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹ := zpow_eq_of_two_exponent_shift (m := k1) (n := k2) H1 1 (-1) (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hp11 := L.pow_eq_of_zpow_eq (v := -1 * c) (e := (k1 : 𝕜) + -1 * (k2 : 𝕜) + -1
      * 1) (r := (-1 : 𝕜) ^ k1 * ((-1 : 𝕜) ^ k2)⁻¹ * (-1 : 𝕜)⁻¹ * (c ^ k1 * (c ^ k2)⁻¹
      * c⁻¹)) (k1 - k2 - 1) (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * c = (-1 : 𝕜) * c by ring, mul_zpow, hz13, hz14])
  have hp12 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hn3 : -1 * c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hz15 : (-c + d * x) ^ (-k2 - 1) = ((-c + d * x) ^ k2)⁻¹ * (-c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 (-1) (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp13 := L.pow_eq_of_zpow_eq (v := -1 * c + d * x) (e := -1 * (k2 : 𝕜) + -1 * 1) (r := ((-c + d
      * x) ^ k2)⁻¹ * (-c + d * x)⁻¹) (-k2 - 1) (hn3)
      (by push_cast; ring) (by
      rw [show -1 * c + d * x = (-c + d * x) by ring, hz15])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2]
  have hn5 : (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) ≠ 0 := by
    rw [show (2 : 𝕜) ^ k2 * (2 : 𝕜) * (b ^ k2 * b ^ 2) * (c + d * x) = 2 * (2 : 𝕜) ^ k2 * b ^ k2
        * b ^ 2 * (c + d * x) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((zpow_ne_zero k2
        (by norm_num)))) ((zpow_ne_zero k2 H4))) (pow_ne_zero _ H4)) ((L.pow.ne_zero _ _ H7))
  refine ⟨⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨hp10.1, hp11.1⟩, ⟨hp12.1, hp1.1⟩,
      hp13.1⟩, (L.pow.ne_zero _ _ H7)⟩, ⟨⟨⟨⟨⟨hp4.1, hp5.1⟩, hr1⟩, ⟨hp6.1, hp7.1⟩, hn5⟩, hp8.1,
      hp9.1, mul_ne_zero ((zpow_ne_zero k2 H4)) (H4)⟩, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((d ^ k2) ^ 2 * d ^ 4 * (-((-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1
      * c) + (-1 : 𝕜) ^ k1 * (-c + d * x) ^ k2 * c ^ k1 * d * x + 2 * (-1 : 𝕜) ^ k2
      * (2 : 𝕜) ^ k2 * c ^ k2 * d ^ k1 * x ^ k1 * c))) / (2 * (-1 : 𝕜) ^ k2 * (-c + d * x) ^ k2
      * (2 : 𝕜) ^ k2 * b ^ k2 * c ^ k2 * d ^ k1 * c * I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2
      * b ^ 2 * (-c + d * x) ^ 2 * (c + d * x) ^ 2)) hs1 ?_
  have hx1 : (-1 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx2 : (-c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 hn2)
  have hx3 : (2 : 𝕜) ^ k2 ≠ 0 := (zpow_ne_zero k2 (by norm_num))
  have hx4 : b ^ k2 ≠ 0 := (zpow_ne_zero k2 H4)
  have hx5 : (c + d * x) ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow.ne_zero _ _ H7))
  have hx6 : c ^ k2 ≠ 0 := (zpow_ne_zero k2 H1)
  have hx7 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx8 : I.root (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx9 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx10 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : -c + d * x ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize x ^ k1 = X1 at *
  generalize (c + d * x) ^ k2 = X2 at *
  generalize I.root (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) 2 = X3 at *
  generalize b ^ k2 = X4 at *
  generalize (-c + d * x) ^ k2 = X5 at *
  generalize d ^ k2 = X6 at *
  generalize (-1 : 𝕜) ^ k1 = X7 at *
  generalize (-1 : 𝕜) ^ k2 = X8 at *
  generalize c ^ k1 = X9 at *
  generalize c ^ k2 = X10 at *
  generalize d ^ k1 = X11 at *
  generalize (2 : 𝕜) ^ k2 = X12 at *
  generalize eD1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : -c + d * x = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule049XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
