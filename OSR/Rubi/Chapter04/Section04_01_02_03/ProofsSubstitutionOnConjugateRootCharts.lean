module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedOffCutSubstitution
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSubstitution
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule

@[expose] public section

/-! # Sine substitution with principal conjugate roots

The two squared linear factors multiply to `a² cos²`.
The half shift is permitted for every exponent on a fixed root chart:
its multiplication identity only uses the shared base, not the order.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots : CalculusRule := { rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution with
  id := "integration.rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:24"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.var "a") (.int 0), .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots.heads : List HeadSemantics := []

def rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts : CalculusRule := { rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts with
  id := "integration.rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.3 (g sin)^p (a+b sin)^m (c+d sin)^n:24"
  offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))),
    (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))],
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

noncomputable def rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.heads : List HeadSemantics := []

theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots.heads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition
      (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 2) rfl))
    have ha : 0 < env "a" := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using
        H₀ _ (List.mem_of_getElem? (i := 1) rfl)
    have ha₀ := ha.ne'
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using
        H₀ _ (List.mem_of_getElem? (i := 0) rfl)
    refine ⟨hf₀, fun σ => env "a" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := by
      have ht : |Real.sin (env "e" + env "f" * v)| < 1 :=
        (sq_lt_one_iff_abs_lt_one _).1 (by nlinarith [sq_pos_of_ne_zero hc])
      have hb : |env "b"| = env "a" := by
        rw [← Real.sqrt_sq_eq_abs]
        have hsq : env "b" ^ 2 = env "a" ^ 2 := by linarith
        rw [hsq, Real.sqrt_sq ha.le]
      have hprod : |env "b" * Real.sin (env "e" + env "f" * v)| < env "a" := by
        rw [abs_mul, hb]; nlinarith
      linarith [(abs_lt.mp hprod).1]
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    rw [s₀, RealRule.rpow_sub_half_eq_div_sqrt x₁]
    refine ⟨fun E hE hx => ?_, by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) | positivity, _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        casesm* _ ∧ _
        constructorm* _ ∧ _ <;>
          first | exact le_of_lt (by assumption) | positivity, ?_⟩
      rw [mul_comm (√(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v))), t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      exact s₂.symm
    · generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize (env "g" * Real.sin (env "e" + env "f" * v)) ^ env "p" = B at *
      generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * v)) ^ env "m" = M at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
      linear_combination (B * M * T) * t - (B * M * T * env "a" * A) * s₂⟩


theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) {F' : Expr} (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.conditions rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.body F'
      [((.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1)))),
       ((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.conditions F' rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.result
      rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.integrals rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.substs := by
  refine L.substitution_holds_of_logarithmic_derivative hM hB _ _ (by rfl) (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      and_true] at hz
  simp only [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts] at hF ⊢
  slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts] at hc hF hz ⊢
  generalize env "I1" = I1, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hS := L.fn.sq (e + f * x)
  have h1 : P.powDefined (g * I.sin (e + f * x)) p := by assumption
  have h2 : P.powDefined (a + b * I.sin (e + f * x)) m := by assumption
  have h3 : P.powDefined (c + d * I.sin (e + f * x)) n := by assumption
  have hb : P.powDefined (a + b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have hb' : P.powDefined (a + -1 * b * I.sin (e + f * x)) 2⁻¹ := by assumption
  have rz := L.root_of_half _ _ 1 hb (by norm_num)
  have rz' := L.root_of_half _ _ 1 hb' (by norm_num)
  have nz := L.pow.ne_zero _ _ hb
  have nz' := L.pow.ne_zero _ _ hb'
  obtain ⟨hneg, hnegv⟩ := L.shift (-1) 0 hb rfl
    (e := -1 * (2⁻¹ : 𝕜)) (by push_cast; ring) rfl
  obtain ⟨hsub, hmul⟩ := L.alg.add _ _ _ h2 hneg
  have hroot := L.pow_half _ nz
  have hnz' := L.root_ne_zero rz' nz'
  have hc0 : I.cos (e + f * x) ≠ 0 := by
    intro hz
    have rel : a ^ 2 + -1 * b ^ 2 = 0 := by assumption
    have hprod : (a + b * I.sin (e + f * x)) * (a + -1 * b * I.sin (e + f * x)) = 0 := by
      linear_combination rel - b ^ 2 * hS + b ^ 2 * (congrArg (· ^ 2) hz)
    exact (mul_ne_zero nz nz') hprod
  have hf : f ≠ 0 := by assumption
  have hpower : P.pow (a + b * I.sin (e + f * x)) (m + -1 * 2⁻¹) =
      P.pow (a + b * I.sin (e + f * x)) m * (I.root (a + b * I.sin (e + f * x)) 2)⁻¹ := by
    simpa only [zpow_neg_one, zpow_zero, mul_one, hroot, hnegv] using hmul
  refine ⟨⟨⟨⟨h1, hsub⟩, h3⟩, rz', hnz'⟩, ⟨⟨⟨nz', rz'⟩, nz, rz⟩, hf, hc0⟩, ?_, ?_, ?_⟩
  · have rel : a ^ 2 + -1 * b ^ 2 = 0 := by assumption
    generalize I.sin (e + f * x) = S at *
    generalize I.cos (e + f * x) = C at *
    have hm : a - b * S ≠ 0 := by simpa only [neg_one_mul, neg_mul, one_mul, sub_eq_add_neg] using nz'
    rw [show a + -1 * b * S = a - b * S by ring]
    field_simp [hm, nz, hc0]
    linear_combination 2 * S * f * (rel - b ^ 2 * hS)
  · rw [hpower]
    generalize P.pow (g * I.sin (e + f * x)) p = X
    generalize P.pow (a + b * I.sin (e + f * x)) m = Y
    generalize P.pow (c + d * I.sin (e + f * x)) n = Z
    simp only [neg_one_mul, neg_mul, one_mul] at hnz' ⊢
    have hnz := L.root_ne_zero rz nz
    field_simp [hnz, hnz', hf, hc0]
  · exact .inr (.inl (mul_ne_zero hc0 hf))

theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.conditions rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.body rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts] at hc' hF
  simp only [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨.of_forall (fun v => by slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts]), ?_⟩
    refine (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f") (by tauto)).const_mul
      (c := -1 * env "b") (mul_ne_zero (by norm_num) (by tauto))).const_add (env "a")).congr fun v => ?_
    slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts]
  · refine ⟨.of_forall (fun v => by slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts]), ?_⟩
    refine (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f") (by tauto)).const_mul
      (c := env "b") (by tauto)).const_add (env "a")).congr fun v => ?_
    slope_values [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts]

/-- Off the branch cut of the new base, over ℂ. -/
theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.heads rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts.heads]) rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts_branch_cuts_thin_complex
    fun E => rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) nonzeroDerivativeMapsAreOpen_complex
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts]))

/-- The order m=1 is not a half-integer; both conjugates are positive at x=0. -/
noncomputable def sine_conjugate_rule024_sample (s : String) : ℝ :=
  if s = "e" then Real.pi / 6 else if s = "c" then 2 else 1

theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots_instance :
    let r := rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots
    let env : String → ℝ := sine_conjugate_rule024_sample
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real PowerExtension.real env c) ∧
      DefinedWithPowers .real PowerExtension.real (Function.update env "x" 0) r.body := by
  norm_num [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionWithPositiveConjugateRoots, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution, sine_conjugate_rule024_sample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Function.update, Real.sin_pi_div_six]

theorem rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts_instance :
    let r := rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts
    let env : String → ℂ := fun s => (sine_conjugate_rule024_sample s : ℂ)
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .complex PowerExtension.complex env c) ∧
      DefinedWithPowers .complex PowerExtension.complex (Function.update env "x" 0) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  norm_num [rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionOffConjugateCuts, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitution, sine_conjugate_rule024_sample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Function.update, rubi04_01_02_03Rule024SinPowerTimesTwoPowersOfLinearInSinSubstitutionAwayFromBranchCuts, undefinedOnBranchCutsOf,
      ← Complex.ofReal_div, ← Complex.ofReal_sin, Real.sin_pi_div_six, Complex.mem_slitPlane_iff, Complex.div_re]

end OSR.Rubi
