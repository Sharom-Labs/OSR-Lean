module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionRule

@[expose] public noncomputable section

/-! # Möbius substitutions at arbitrary logarithm orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder : CalculusRule :=
  { rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution with
    id := "integration.rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:15"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
    .int (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "g")))) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.x rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.conditions rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.body rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.result rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.integrals
        rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0 hm hq hb
  obtain ⟨k, hm⟩ := hm
  have i1 : (k : 𝕂) + 1 = ((k + 1 : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : (k : 𝕂) + 2 = ((k + 2 : ℤ) : 𝕂) := by push_cast; rfl
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (k + 1) * ((env "g") *
      ((env "b"))⁻¹) ^ k, fun v => ((env "a") + (env "b") * v) * ((env "c") + (env "d") * v)⁻¹,
      fun v hF => ?_⟩
  simp only [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  rw [hm] at hF ⊢
  obtain ⟨k₁, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hf : (env "f") + (env "g") * v = (env "g") * ((env "b"))⁻¹ * ((env "a") + (env "b") * v) :=
      by field_simp; linear_combination hq
  have h1 := L.pow.ne_zero _ _ k₁
  rw [hf] at h1
  have hW := right_ne_zero_of_mul h1
  have hg := left_ne_zero_of_mul h1
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  simp only [i2, L.pow.pow_int]
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨L.pow.int_defined _ _ (mul_ne_zero hW
      (inv_ne_zero hu)), ⟨k₂, k₃⟩, k₄⟩, L.pow.int_defined _ _ hy0, zpow_ne_zero _ hy0⟩, _,
    hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "g" (by decide) (by decide), hE "m"
      (by decide) (by decide), hm, i1, L.pow.pow_int, and_true]
    exact ⟨L.pow.int_defined _ _ h0, hb, L.pow.int_defined _ _ hg⟩
  · generalize P.pow ((env "A") + (env "B") * I.ln ((env "e") * P.pow (((env "a") +
      (env "b") * v) * ((env "c") + (env "d") * v)⁻¹) (env "n"))) (env "p") = T
    rw [hf]
    generalize ((env "b") * (env "c") + -((env "a") * (env "d"))) = D' at h0 ⊢
    generalize ((env "c") + (env "d") * v) = U' at hu ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hu, zpow_ofNat]
    field_simp

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_real : rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.HoldsForAllExponents .real := rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_complex : rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws InterpretationLaws.complex

def rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder : CalculusRule :=
  { rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution with
    id := "integration.rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder"
    legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:17"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
    .int (.var "m"),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "g")))) (.int 0),
    .ne (.var "d") (.int 0)] }

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.x rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.conditions rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.body rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.result rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.integrals
        rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hm := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hd := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 3) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0 hm hq hd
  obtain ⟨k, hm⟩ := hm
  have i1 : (k : 𝕂) + 1 = ((k + 1 : ℤ) : 𝕂) := by push_cast; rfl
  have i2 : (k : 𝕂) + 2 = ((k + 2 : ℤ) : 𝕂) := by push_cast; rfl
  refine ⟨fun _ => ((env "b") * (env "c") + -((env "a") * (env "d"))) ^ (k + 1) * ((env "g") *
      ((env "d"))⁻¹) ^ k, fun v => ((env "a") + (env "b") * v) * ((env "c") + (env "d") * v)⁻¹,
      fun v hF => ?_⟩
  simp only [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  rw [hm] at hF ⊢
  obtain ⟨k₁, ⟨⟨hu, k₂⟩, k₃⟩, k₄⟩ := hF
  have hf : (env "f") + (env "g") * v = (env "g") * ((env "d"))⁻¹ * ((env "c") + (env "d") * v) :=
      by field_simp; linear_combination hq
  have hg := left_ne_zero_of_mul (hf ▸ L.pow.ne_zero _ _ k₁)
  have hy : (env "b") + -((env "d") * (((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹)) = ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ := by field_simp; ring
  have hy0 : ((env "b") * (env "c") + -((env "a") * (env "d"))) * ((env "c") +
      (env "d") * v)⁻¹ ≠ 0 := mul_ne_zero h0 (inv_ne_zero hu)
  have hder : HasStrictDerivAt (fun v => ((env "a") + (env "b") * v) * ((env "c") +
      (env "d") * v)⁻¹) (((env "b") * (env "c") + -((env "a") * (env "d"))) * (((env "c") +
      (env "d") * v) ^ 2)⁻¹) v := by
    refine ((hasStrictDerivAt_affine _ _ v).fun_mul
      (show HasStrictDerivAt (fun v => ((env "c") + (env "d") * v)⁻¹) (-(((env "c") +
          (env "d") * v) ^ 2)⁻¹ * (env "d")) v from
        (hasStrictDerivAt_inv hu).comp v (hasStrictDerivAt_affine _ _ v))).congr_deriv ?_
    field_simp; ring
  rw [hy]
  simp only [i2, L.pow.pow_int]
  refine ⟨hasDerivAt_const _ _, hu, fun E hE _ => ?_, ⟨⟨⟨k₂, k₃⟩, k₄⟩, L.pow.int_defined _ _ hy0,
      zpow_ne_zero _ hy0⟩, _,
    hder, mul_ne_zero h0 (inv_ne_zero (pow_ne_zero 2 hu)), ?_⟩
  · simp only [hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "c" (by decide)
      (by decide), hE "d" (by decide) (by decide), hE "g" (by decide) (by decide), hE "m"
      (by decide) (by decide), hm, i1, L.pow.pow_int, and_true]
    exact ⟨L.pow.int_defined _ _ h0, hd, L.pow.int_defined _ _ hg⟩
  · generalize P.pow ((env "A") + (env "B") * I.ln ((env "e") * P.pow (((env "a") +
      (env "b") * v) * ((env "c") + (env "d") * v)⁻¹) (env "n"))) (env "p") = T
    rw [hf]
    generalize ((env "b") * (env "c") + -((env "a") * (env "d"))) = D' at h0 ⊢
    generalize ((env "c") + (env "d") * v) = U' at hu ⊢
    simp only [mul_zpow, inv_zpow, zpow_add₀ h0, zpow_add₀ hu, zpow_ofNat]
    field_simp

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_real : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.HoldsForAllExponents .real := rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_complex : rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_holds_of_laws InterpretationLaws.complex

/-- The ratio is `x/(1+x)`; the logarithm has exponent `−1/2`. -/
def mobiusLogWeightSample01 {K : Type} [Field K] (f : K) (s : String) : K :=
  if s = "f" then f else if s = "a" ∨ s = "m" ∨ s = "q" ∨ s = "n" ∨ s = "B" then 0 else
  if s = "p" then -(1/2) else 1

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_instance_real :
    (∀ c ∈ rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.conditions, ConditionHoldsWithPowers .real .real (mobiusLogWeightSample01 0) c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update (mobiusLogWeightSample01 0) "x" v) rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, mobiusLogWeightSample01, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    have hY := add_pos zero_lt_one hv
    have hR := mul_pos hv (inv_pos.mpr hY)
    norm_num [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, mobiusLogWeightSample01, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_neg_one, Real.rpow_zero, hY.ne', hv, hY, hR]

theorem rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_instance_complex :
    (∀ c ∈ rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (mobiusLogWeightSample01 0) c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.varyingVariables (Function.update (mobiusLogWeightSample01 0) "x" v) rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, mobiusLogWeightSample01, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hY : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hne : (1 : ℂ) + 1 ≠ 0 := by norm_num
    have hR : ∀ᶠ v : ℂ in 𝓝 1, v * (1+v)⁻¹ ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v * (1+v)⁻¹) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.normSq_apply]))
    filter_upwards [hX, hY, hR] with v hv hY hR
    norm_num [rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, rubi03_02_01Rule016LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, mobiusLogWeightSample01, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_neg_one, Complex.cpow_zero, Complex.slitPlane_ne_zero hY, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv, hY, hR]

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_instance_real :
    (∀ c ∈ rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.conditions, ConditionHoldsWithPowers .real .real (mobiusLogWeightSample01 1) c) ∧
    ∀ᶠ v : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update (mobiusLogWeightSample01 1) "x" v) rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, mobiusLogWeightSample01, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.real, intValue?_eq_some_iff]
  · filter_upwards [lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    have hY := add_pos zero_lt_one hv
    have hR := mul_pos hv (inv_pos.mpr hY)
    norm_num [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, mobiusLogWeightSample01, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_neg_one, Real.rpow_zero, hY.ne', hv, hY, hR]

theorem rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder_instance_complex :
    (∀ c ∈ rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex (mobiusLogWeightSample01 1) c) ∧
    ∀ᶠ v : ℂ in 𝓝 1, HasValueOffCuts .complex .complex .complex rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.varyingVariables (Function.update (mobiusLogWeightSample01 1) "x" v) rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder.body := by
  refine ⟨?_, ?_⟩
  · norm_num [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, mobiusLogWeightSample01, ConditionHoldsWithPowers, ConditionHoldsWithPrincipalValues,
      DefinedWithPowers, HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, intValue?_eq_some_iff]
  · have hX : ∀ᶠ v : ℂ in 𝓝 1, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp)
    have hY : ∀ᶠ v : ℂ in 𝓝 1, 1+v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1+v) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hne : (1 : ℂ) + 1 ≠ 0 := by norm_num
    have hR : ∀ᶠ v : ℂ in 𝓝 1, v * (1+v)⁻¹ ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => v * (1+v)⁻¹) 1 by fun_prop).eventually_mem
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff, Complex.inv_re, Complex.normSq_apply]))
    filter_upwards [hX, hY, hR] with v hv hY hR
    norm_num [rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAtAnyLogOrder, rubi03_02_01Rule018LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, mobiusLogWeightSample01, DefinedWithPowers,
      HasValueOffCuts, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_neg_one, Complex.cpow_zero, Complex.slitPlane_ne_zero hY, PrincipalDomain.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList, hv, hY, hR]

end OSR.Rubi
