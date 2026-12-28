module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutTangents
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.RealRule
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.7: real tangent substitutions with arbitrary quartic order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem cos_linear_excluded_points_are_isolated (E : HeadInterpretation ℝ)
    (cs : List Condition) (body : Expr) (hf : .ne (.var "f") (.int 0) ∈ cs) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" cs body [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] := by
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  have hf0 : env "f" ≠ 0 := by simpa [evalWithPowers] using (hc _ hf).2.2
  exact ((InterpretationLaws.realWithHeads E).fn.eventually_cos_linear_ne_zero (env "e") hf0 t).mono
    fun v hv => ⟨by trivial, by simpa [evalWithPowers] using hv⟩

/-- The quartic is multiplied only by the square of a positive real scale. -/
def rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower : CalculusRule := { rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:59"
  offCutComplex := []
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads := rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_on_real_chart (E : HeadInterpretation ℝ) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.conditions rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.int 0))]) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.conditions F' rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.result
      rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.integrals rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_logarithmic_derivative nonzeroDerivativeMapsAreOpen_real hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower] at hc hz ⊢
  change TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body at hF
  slope_values [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p at *
  have c0 : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hz
  obtain ⟨hφ', f0⟩ := hc
  have A0 := L.pow.ne_zero _ _ hF
  have hT := L.fn.tan_of _ c0
  have hs := L.fn.sec_of _ c0
  have g1 := FunctionHasDerivativeAt.sec L.fn hs rfl
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have v0 := L.fn.sec_ne_zero hs
  have q := L.fn.sq (e + f * x)
  have eV : (FieldInterpretation.real.withHeadInterpretation E).fn .sec (e + f * x) ^ 2 = 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]
    generalize hC : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at q c0 ⊢
    field_simp
    linear_combination -q
  have eU : 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹ ^ 2 := by rw [← eV, L.fn.sec_eq]
  have U0 : 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 ≠ 0 := eV ▸ pow_ne_zero 2 v0
  have hφ := hφ'.1
  have φ0 := hφ'.2
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "ff" [e, f] = φ at *
  have s1 : ∀ y, y * φ ^ 2 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 2 = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := fun y => by field_simp
  have s2 : ∀ y, y * φ ^ 4 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 4 = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4 := fun y => by field_simp
  have s3 : φ ^ 2 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 2 = (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by field_simp
  have s4 : ∀ y, y * φ * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) := fun y => by field_simp
  have j0 : (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) * f * φ⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero U0 f0) (inv_ne_zero φ0)
  simp only [s1, s2, s3, s4]
  have eD : a + 2 * a * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 + (a + b) * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4 = (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4) * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 := by
    rw [eU, L.fn.tan_eq]
    field_simp
    linear_combination a * ((FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 2 + (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) ^ 2 + 1) * q
  have UP : 0 < 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by positivity
  have hDp : (PowerExtension.realWithHeads E).powDefined (a + 2 * a * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 + (a + b) * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4) p := by
    rw [eD]
    exact (RealRule.mul_rpow hF (.inl (sq_pos_of_pos UP))).1
  have D0 := L.pow.ne_zero _ _ hDp
  have EU : (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p + 1) =
      (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) := by
    simpa only [PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_one] using Real.rpow_add UP (2 * p) 1
  refine ⟨⟨⟨hT, hφ, φ0⟩, g2⟩, ⟨⟨⟨hφ, hφ⟩, hDp⟩, ⟨hφ, .inl UP⟩, ?_⟩,
    ⟨⟨⟨⟨hφ, φ0⟩, A0, hF⟩, ⟨hs, v0, g1⟩, .inl (sq_pos_of_ne_zero v0)⟩, f0, ⟨⟨hT, hT⟩, D0, g2, g2⟩, hDp⟩, ?_, ?_, .inr (.inl j0)⟩
  · exact (Real.rpow_pos_of_pos UP _).ne'
  · rw [eD, eU, L.fn.sec_eq, L.fn.tan_eq]
    obtain ⟨W, hW⟩ : ∃ W, W = a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4 := ⟨_, rfl⟩
    rw [← hW] at A0 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = c at *
    field_simp
    grind
  · rw [eV, EU]
    have X0 := L.alg.ne_zero _ _ hF
    have Y0 := L.alg.ne_zero _ _ hDp
    have Z0 : (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) ≠ 0 := (Real.rpow_pos_of_pos UP (2 * p)).ne'
    generalize (PowerExtension.realWithHeads E).pow (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4) p = X at *
    generalize (PowerExtension.realWithHeads E).pow (a + 2 * a * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 + (a + b) * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4) p = Y at *
    generalize (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) = Z at *
    generalize 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = U at *
    field_simp

/-- The quartic is multiplied only by the square of a positive real scale. -/
def rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower : CalculusRule := { rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:65"
  offCutComplex := []
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.var "m") (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads := rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_on_real_chart (E : HeadInterpretation ℝ) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.conditions rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.int 0))]) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.conditions F' rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.result
      rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.integrals rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_logarithmic_derivative nonzeroDerivativeMapsAreOpen_real hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower] at hc hz ⊢
  change TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body at hF
  slope_values [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  have c0 : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hz
  obtain ⟨hφ', ⟨M, hM'⟩, f0⟩ := hc
  have hm := hF.1
  have S0 := L.pow.ne_zero _ _ hm
  obtain rfl : m = ((2 * M : ℤ) : ℝ) := by push_cast; linear_combination 2 * hM'
  have A0 := L.pow.ne_zero _ _ hF.2
  have hT := L.fn.tan_of _ c0
  have hs := L.fn.sec_of _ c0
  have g1 := FunctionHasDerivativeAt.sec L.fn hs rfl
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have v0 := L.fn.sec_ne_zero hs
  have q := L.fn.sq (e + f * x)
  have eV : (FieldInterpretation.real.withHeadInterpretation E).fn .sec (e + f * x) ^ 2 = 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]
    generalize hC : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at q c0 ⊢
    field_simp
    linear_combination -q
  have eU : 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹ ^ 2 := by rw [← eV, L.fn.sec_eq]
  have U0 : 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 ≠ 0 := eV ▸ pow_ne_zero 2 v0
  have hφ := hφ'.1
  have φ0 := hφ'.2
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "ff" [e, f] = φ at *
  have s1 : ∀ y, y * φ ^ 2 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 2 = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := fun y => by field_simp
  have s2 : ∀ y, y * φ ^ 4 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 4 = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4 := fun y => by field_simp
  have s3 : φ ^ 2 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 2 = (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by field_simp
  have s4 : ∀ y, y * φ * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) := fun y => by field_simp
  have j0 : (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) * f * φ⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero U0 f0) (inv_ne_zero φ0)
  simp only [s1, s2, s3, s4]
  have eD : a * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 + b * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4 = (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4) * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 := by
    rw [eU, L.fn.tan_eq]
    field_simp
    
  have UP : 0 < 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by positivity
  have hDp : (PowerExtension.realWithHeads E).powDefined (a * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 + b * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4) p := by
    rw [eD]
    exact (RealRule.mul_rpow hF.2 (.inl (sq_pos_of_pos UP))).1
  have D0 := L.pow.ne_zero _ _ hDp
  have EU : (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p + 1) =
      (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) := by
    simpa only [PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_one] using Real.rpow_add UP (2 * p) 1
  have T0 : (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ≠ 0 := by rw [L.fn.tan_eq]; exact mul_ne_zero S0 (inv_ne_zero c0)
  have EM : ((2 * M : ℤ) : ℝ) * 2⁻¹ + 2 * p + 1 = (M : ℝ) + (2 * p + 1) := by
    push_cast at hM' ⊢
    linear_combination hM'
  have E4 : ((2 * M : ℤ) : ℝ) + 1 = ((2 * M + 1 : ℤ) : ℝ) := by push_cast; ring
  refine ⟨⟨⟨hT, hφ, φ0⟩, g2⟩, ⟨⟨L.pow.int_defined _ _ (mul_ne_zero T0 (inv_ne_zero φ0)), ⟨hφ, hφ⟩, hDp⟩, ⟨hφ, .inl UP⟩, ?_⟩,
    ⟨⟨⟨⟨⟨hφ, φ0⟩, E4 ▸ L.pow.int_defined _ _ φ0⟩, A0, hF.2⟩, ⟨hs, v0, g1⟩, .inl (sq_pos_of_ne_zero v0)⟩, f0, ⟨⟨hT, hT⟩, D0, g2, g2⟩, hDp⟩, ?_, ?_, .inr (.inl j0)⟩
  · exact (Real.rpow_pos_of_pos UP _).ne'
  · rw [eD, eU, L.fn.sec_eq, L.fn.tan_eq]
    obtain ⟨W, hW⟩ : ∃ W, W = a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4 := ⟨_, rfl⟩
    rw [← hW] at A0 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = c at *
    refine Eq.trans (b := 4 * p * f * s * (c * W)⁻¹ * (b * s ^ 2 * c ^ 2 + W - (a + b * s ^ 2))) (by field_simp; ring) ?_
    rw [hW, show b * s ^ 2 * c ^ 2 + (a + b * s ^ 4) - (a + b * s ^ 2) = 0 by linear_combination b * s ^ 2 * q, mul_zero]
  · have eM : (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ M = ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) ^ (2 * M))⁻¹ := by
      rw [eU, zpow_mul, ← inv_zpow]; norm_cast; rw [inv_pow]
    rw [EM, E4, eV]
    have hAdd : (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ((M : ℝ) + (2 * p + 1)) =
        (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (M : ℝ) *
          (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p + 1) := Real.rpow_add UP _ _
    rw [hAdd, EU]
    simp only [L.pow.pow_int]
    rw [eM, mul_zpow, zpow_add_one₀ φ0, inv_zpow, L.fn.tan_eq, mul_zpow, inv_zpow, ← L.fn.tan_eq]
    have X0 := L.alg.ne_zero _ _ hF.2
    have Y0 := L.alg.ne_zero _ _ hDp
    have Z0 : (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) ≠ 0 := (Real.rpow_pos_of_pos UP (2 * p)).ne'
    have C0 := zpow_ne_zero (2 * M) c0
    have F0 := zpow_ne_zero (2 * M) φ0
    generalize (PowerExtension.realWithHeads E).pow (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4) p = X at *
    generalize (PowerExtension.realWithHeads E).pow (a * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 + b * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4) p = Y at *
    generalize (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) = Z at *
    generalize 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = U at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) ^ (2 * M) = C at *
    generalize φ ^ (2 * M) = G at *
    field_simp

/-- The quartic is multiplied only by the square of a positive real scale. -/
def rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower : CalculusRule := { rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:72"
  offCutComplex := []
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads := rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_on_real_chart (E : HeadInterpretation ℝ) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.conditions rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.int 0))]) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.conditions F' rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.result
      rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.integrals rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_logarithmic_derivative nonzeroDerivativeMapsAreOpen_real hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower] at hc hz ⊢
  change TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.body at hF
  slope_values [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "p" = p at *
  have c0 : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) ≠ 0 := L.pow.ne_zero _ _ hz
  obtain ⟨hφ', f0⟩ := hc
  have hm := hF.1.2
  have A0 := L.pow.ne_zero _ _ hF.2
  have hT := L.fn.tan_of _ c0
  have hs := L.fn.sec_of _ c0
  have g1 := FunctionHasDerivativeAt.sec L.fn hs rfl
  have g2 := FunctionHasDerivativeAt.tan L.fn hT rfl
  have v0 := L.fn.sec_ne_zero hs
  have q := L.fn.sq (e + f * x)
  have eV : (FieldInterpretation.real.withHeadInterpretation E).fn .sec (e + f * x) ^ 2 = 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by
    rw [L.fn.sec_eq, L.fn.tan_eq]
    generalize hC : (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = C at q c0 ⊢
    field_simp
    linear_combination -q
  have eU : 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = ((FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x))⁻¹ ^ 2 := by rw [← eV, L.fn.sec_eq]
  have U0 : 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 ≠ 0 := eV ▸ pow_ne_zero 2 v0
  have hφ := hφ'.1
  have φ0 := hφ'.2
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "ff" [e, f] = φ at *
  have s1 : ∀ y, y * φ ^ 2 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 2 = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := fun y => by field_simp
  have s2 : ∀ y, y * φ ^ 4 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 4 = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4 := fun y => by field_simp
  have s3 : φ ^ 2 * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) ^ 2 = (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by field_simp
  have s4 : ∀ y, y * φ * ((FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) * φ⁻¹) = y * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) := fun y => by field_simp
  have j0 : (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) * f * φ⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero U0 f0) (inv_ne_zero φ0)
  simp only [s1, s2, s3, s4]
  have eD : a * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 + b * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4 = (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4) * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 := by
    rw [eU, L.fn.tan_eq]
    field_simp
    
  have UP : 0 < 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by positivity
  have hDp : (PowerExtension.realWithHeads E).powDefined (a * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 + b * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4) p := by
    rw [eD]
    exact (RealRule.mul_rpow hF.2 (.inl (sq_pos_of_pos UP))).1
  have D0 := L.pow.ne_zero _ _ hDp
  have EU : (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p + 1) =
      (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) := by
    simpa only [PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_one] using Real.rpow_add UP (2 * p) 1
  refine ⟨⟨⟨hT, hφ, φ0⟩, g2⟩, ⟨⟨⟨hφ, hm⟩, ⟨hφ, hφ⟩, hDp⟩, ⟨hφ, .inl UP⟩, ?_⟩,
    ⟨⟨⟨⟨hφ, φ0⟩, A0, hF.2⟩, ⟨hs, v0, g1⟩, .inl (sq_pos_of_ne_zero v0)⟩, f0, ⟨⟨hT, hT⟩, D0, g2, g2⟩, hDp⟩, ?_, ?_, .inr (.inl j0)⟩
  · exact (Real.rpow_pos_of_pos UP _).ne'
  · rw [eD, eU, L.fn.sec_eq, L.fn.tan_eq]
    obtain ⟨W, hW⟩ : ∃ W, W = a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4 := ⟨_, rfl⟩
    rw [← hW] at A0 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = c at *
    refine Eq.trans (b := 4 * p * f * s * (c * W)⁻¹ * (b * s ^ 2 * c ^ 2 + W - (a + b * s ^ 2))) (by field_simp; ring) ?_
    rw [hW, show b * s ^ 2 * c ^ 2 + (a + b * s ^ 4) - (a + b * s ^ 2) = 0 by linear_combination b * s ^ 2 * q, mul_zero]
  · rw [eV, EU]
    have X0 := L.alg.ne_zero _ _ hF.2
    have Y0 := L.alg.ne_zero _ _ hDp
    have Z0 : (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) ≠ 0 := (Real.rpow_pos_of_pos UP (2 * p)).ne'
    generalize (PowerExtension.realWithHeads E).pow (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 4) p = X at *
    generalize (PowerExtension.realWithHeads E).pow (a * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) ^ 2 + b * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 4) p = Y at *
    generalize (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) (2 * p) = Z at *
    generalize 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = U at *
    field_simp


theorem rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads, rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  refine ⟨cos_linear_excluded_points_are_isolated E _ _ (List.mem_of_getElem? (i := 1) rfl), ?_⟩
  exact rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_on_real_chart E
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] _ fun env _ x _ hp => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have h := hp (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (List.mem_singleton_self _)
      exact .inr ⟨h, ⟨0, by simp [exprValue]⟩⟩)

theorem rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_instance_real :
    let r := rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower, rubi04_01_07Rule043PowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads, rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  refine ⟨cos_linear_excluded_points_are_isolated E _ _ (List.mem_of_getElem? (i := 2) rfl), ?_⟩
  exact rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_on_real_chart E
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] _ fun env _ x _ hp => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have h := hp (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (List.mem_singleton_self _)
      exact .inr ⟨h, ⟨0, by simp [exprValue]⟩⟩)

theorem rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_instance_real :
    let r := rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower, rubi04_01_07Rule053SinPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, hs, hc, ht, hs.ne', hc.ne', ht.ne']

theorem rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower.heads, rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  refine ⟨cos_linear_excluded_points_are_isolated E _ _ (List.mem_of_getElem? (i := 1) rfl), ?_⟩
  exact rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_holds_on_real_chart E
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] _ fun env _ x _ hp => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have h := hp (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (List.mem_singleton_self _)
      exact .inr ⟨h, ⟨0, by simp [exprValue]⟩⟩)

theorem rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower_instance_real :
    let r := rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionWithRealQuarticPower, rubi04_01_07Rule067TanPowerTimesPowerOfQuarticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, hs, hc, ht, hs.ne', hc.ne', ht.ne']

end OSR.Rubi
