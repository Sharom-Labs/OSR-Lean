module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutTangents
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.RealRule
import OSR.Toolkit.TrigReduction

@[expose] public section

/-! # Rubi section 4.1.7: real tangent substitution with an arbitrary quadratic order -/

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

/-- The quadratic is multiplied only by a positive real scale. -/
def rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower : CalculusRule := { rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:35"
  offCutComplex := []
  excluded := [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))]
  conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.heads := rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads

theorem rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower_holds_on_real_chart (E : HeadInterpretation ℝ) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.conditions rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.body F'
      [((.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))), (.int 0))]) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.conditions F' rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.result
      rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.integrals rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.substs := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_logarithmic_derivative nonzeroDerivativeMapsAreOpen_real hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower] at hc hz ⊢
  change TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
    (Function.update env "x" x) rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.body at hF
  slope_values [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "p" = p, env "A" = A, env "B" = B at *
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
    rw [L.fn.sec_eq, L.fn.tan_eq]; field_simp; linear_combination -q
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
  have eD : a + (a + b) * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 2) * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) := by
    rw [eU, L.fn.tan_eq]
    field_simp
    linear_combination a * q
  have UP : 0 < 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 := by positivity
  have hV : (PowerExtension.realWithHeads E).powDefined ((FieldInterpretation.real.withHeadInterpretation E).fn .sec (e + f * x) ^ 2) p := .inl (sq_pos_of_ne_zero v0)
  have hD : (PowerExtension.realWithHeads E).powDefined (a + (a + b) * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) p := by
    rw [eD]
    exact (RealRule.mul_rpow hF (.inl UP)).1
  have D0 := L.pow.ne_zero _ _ hD
  have hU : (PowerExtension.realWithHeads E).powDefined (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) p := eV ▸ hV
  have E1 : p + 2 = p + ((2 : ℤ) : ℝ) := by push_cast; ring
  have hU2 := L.pow.shift_defined _ _ 2 hU
  have eU2 := L.pow.pow_add_int _ p 2 U0
  rw [← E1] at hU2 eU2
  refine ⟨⟨⟨hT, hφ, φ0⟩, g2⟩, ⟨⟨⟨hφ, hD⟩, hφ⟩, ⟨hφ, hU2⟩, L.alg.ne_zero _ _ hU2⟩,
    ⟨⟨⟨⟨hφ, φ0⟩, A0, hF⟩, ⟨hs, v0, g1⟩, hV⟩, f0, ⟨hT, D0, g2⟩, hD⟩, ?_, ?_, .inr (.inl j0)⟩
  · rw [eD, eU, L.fn.sec_eq, L.fn.tan_eq]
    obtain ⟨W, hW⟩ : ∃ W, W = a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 2 := ⟨_, rfl⟩
    rw [← hW] at A0 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) = s at *
    generalize (FieldInterpretation.real.withHeadInterpretation E).cos (e + f * x) = c at *
    field_simp
    grind
  · have eR : A + (A + B) * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = (A + B * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 2) * (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) := by
      rw [eU, L.fn.tan_eq]; field_simp; linear_combination A * q
    rw [eU2, eV, eR, zpow_ofNat]
    have X0 := L.alg.ne_zero _ _ hF
    have Y0 := L.alg.ne_zero _ _ hD
    have Z0 := L.alg.ne_zero _ _ hU
    generalize (PowerExtension.realWithHeads E).pow (a + b * (FieldInterpretation.real.withHeadInterpretation E).sin (e + f * x) ^ 2) p = X at *
    generalize (PowerExtension.realWithHeads E).pow (a + (a + b) * (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) p = Y at *
    generalize (PowerExtension.realWithHeads E).pow (1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2) p = Z at *
    generalize 1 + (FieldInterpretation.real.withHeadInterpretation E).tan (e + f * x) ^ 2 = U at *
    field_simp

theorem rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.heads rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower.heads, rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts.heads], fun E _ => ?_⟩
  refine ⟨cos_linear_excluded_points_are_isolated E _ _ (List.mem_of_getElem? (i := 1) rfl), ?_⟩
  exact rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower_holds_on_real_chart E
    (restrictedIntegrandHasValueAndPowers_real E _ _ [(.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))] _ fun env _ x _ hp => by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      have h := hp (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (List.mem_singleton_self _)
      exact .inr ⟨h, ⟨0, by simp [exprValue]⟩⟩)

theorem rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower_instance_real :
    let r := rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "b" then 0 else if s = "m" then 1/3 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  norm_num [rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionWithRealQuadraticPower, rubi04_01_07Rule006PowerOfQuadraticBinomialInSinTimesQuadraticBinomialInSinSubstitutionAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, hs, hc, ht, hs.ne', hc.ne', ht.ne']

end OSR.Rubi
