module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.OffCutWeights
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Trigonometric bases vary

The functions `sin`, `cos`, `tan`, `cot`, `sec` and `csc` of `a + b x` with `b ≠ 0`, and powers of
them, vary where they have a value.  So the branch cut of a base with such a term is thin. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {E : HeadInterpretation ℂ} {t a b : ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E

theorem hasNonzeroDerivativeNear_sine (hb : b ≠ 0) : HasNonzeroDerivativeNear t fun v => (J).sin (a + b * v) := hasNonzeroDerivativeNear_sin a hb t

theorem hasNonzeroDerivativeNear_cosine (hb : b ≠ 0) : HasNonzeroDerivativeNear t fun v => (J).cos (a + b * v) := hasNonzeroDerivativeNear_cos a hb t

theorem hasNonzeroDerivativeNear_tangent (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).tanDefined (a + b * v)) :
    HasNonzeroDerivativeNear t fun v => (J).tan (a + b * v) := by
  have F := TrigAndExpLaws.complexWithHeads E
  refine ⟨_, nhdsWithin_le_nhds (hd.mono fun v hv =>
    ⟨(FunctionHasDerivativeAt.tan F hv rfl).1.comp v (FractionalPower.hasDerivAt_const_add_const_mul a b v), mul_ne_zero ?_ hb⟩)⟩
  have h0 := F.tan_ne _ hv
  have h1 := F.sq (a + b * v)
  change 1 + (J).tan (a + b * v) ^ 2 ≠ 0
  rw [F.tan_eq]
  intro h
  field_simp at h
  exact one_ne_zero (by linear_combination h - h1)

theorem hasNonzeroDerivativeNear_cotangent (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .cot (a + b * v)) :
    HasNonzeroDerivativeNear t fun v => (J).fn .cot (a + b * v) := by
  have F := TrigAndExpLaws.complexWithHeads E
  refine ⟨_, nhdsWithin_le_nhds (hd.mono fun v hv =>
    ⟨(FunctionHasDerivativeAt.cot F hv rfl).1.comp v (FractionalPower.hasDerivAt_const_add_const_mul a b v), mul_ne_zero ?_ hb⟩)⟩
  have h0 := F.cot_ne _ hv
  have h1 := F.sq (a + b * v)
  change -(1 + (J).fn .cot (a + b * v) ^ 2) ≠ 0
  rw [F.cot_eq]
  intro h
  field_simp at h
  exact one_ne_zero (by linear_combination -h - h1)

theorem hasNonzeroDerivativeNear_secant (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .sec (a + b * v)) :
    HasNonzeroDerivativeNear t fun v => (J).fn .sec (a + b * v) := by
  have F := TrigAndExpLaws.complexWithHeads E
  refine ⟨_, ((hd.filter_mono nhdsWithin_le_nhds).and (F.eventually_sin_linear_ne_zero a hb t)).mono fun v hv =>
    ⟨(FunctionHasDerivativeAt.sec F hv.1 rfl).1.comp v (FractionalPower.hasDerivAt_const_add_const_mul a b v), mul_ne_zero ?_ hb⟩⟩
  have h0 := F.sec_ne _ hv.1
  change (J).fn .sec (a + b * v) * (J).tan (a + b * v) ≠ 0
  rw [F.sec_eq, F.tan_eq]
  exact mul_ne_zero (inv_ne_zero h0) (mul_ne_zero hv.2 (inv_ne_zero h0))

theorem hasNonzeroDerivativeNear_cosecant (hb : b ≠ 0) (hd : ∀ᶠ v in 𝓝 t, (J).fnDefined .csc (a + b * v)) :
    HasNonzeroDerivativeNear t fun v => (J).fn .csc (a + b * v) := by
  have F := TrigAndExpLaws.complexWithHeads E
  refine ⟨_, ((hd.filter_mono nhdsWithin_le_nhds).and (F.eventually_cos_linear_ne_zero a hb t)).mono fun v hv =>
    ⟨(FunctionHasDerivativeAt.csc F hv.1 rfl).1.comp v (FractionalPower.hasDerivAt_const_add_const_mul a b v), mul_ne_zero ?_ hb⟩⟩
  have h0 := F.csc_ne _ hv.1
  change -((J).fn .csc (a + b * v) * (J).fn .cot (a + b * v)) ≠ 0
  rw [F.csc_eq, F.cot_eq]
  exact neg_ne_zero.2 (mul_ne_zero (inv_ne_zero h0) (mul_ne_zero hv.2 (inv_ne_zero h0)))

/-- A power of a base that varies. -/
theorem HasNonzeroDerivativeNear.power {f : ℂ → ℂ} {n : ℂ} (h : HasNonzeroDerivativeNear t f) (hn : n ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (f v) n) :
    HasNonzeroDerivativeNear t fun v => (PowerExtension.complexWithHeads E).pow (f v) n :=
  h.pow hn hd

end OSR.Toolkit
