module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRule038
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HeadFree
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.RealRule
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Affine substitution with three arbitrary binomial powers

The chain rule uses only the proportionality of the two affine forms and the
local constancy of their power quotient. The three binomials are transported
unchanged, regardless of their coefficients or exponents.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Affine substitution on the real power domain. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain : CalculusRule := { rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:34"
  description := "Affine substitution on the real power domain"
  conditions := [.eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "v1") (.int 0),
    .or (.int (.var "m")) (.gt (.app2 .mul (.var "u1") (.pow (.var "v1") (.int (-1)))) (.int 0))] }

def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain.heads : List HeadSemantics := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads

/-- Instance: `m = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain.heads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain.heads, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads], fun E _ => substitutionHoldsForAllExponents_withHeadInterpretation E (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (substitutionHoldsForAllExponents_of_constant_factor (by decide) fun env H₀ => by
      have hv1 : env "v1" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "v1") (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
      have hq : env "u0" * env "v1" = env "u1" * env "v0" := by
        simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using (H₀ _ (List.mem_of_getElem? (i := 0) rfl))
      have h₀ : ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env (.or (.int (.var "m")) (.gt (.app2 .mul (.var
        "u1") (.pow (.var "v1") (.int (-1)))) (.int 0))) := (H₀ _ (List.mem_of_getElem? (i := 2)
        rfl))
      have hr : (∃ k : ℤ, env "m" = k) ∨ 0 < env "u1" * (env "v1")⁻¹ :=
        h₀.imp (fun h => RealRule.exists_int_eval_eq_of_condition (e := .var "m") h) fun h => by
          simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.real, RealRule.real_extension_pow_eq_rpow, Real.rpow_neg_one, hv1] using h
      refine ⟨(env "u1" * (env "v1")⁻¹) ^ env "m" * (env "v1")⁻¹, fun v => env "v0" + env "v1" * v,
        fun v hF => ?_⟩
      dsimp only [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionRealAffineDomain, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hF ⊢
      simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
        RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
        RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
        RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
        Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true] at hF ⊢
      have eu : env "u0" + env "u1" * v = env "u1" * (env "v1")⁻¹ * (env "v0" + env "v1" * v) := by
        field_simp
        linear_combination hq
      have hD : HasStrictDerivAt (fun w => env "v0" + env "v1" * w) (env "v1") v := by
        simpa using ((hasStrictDerivAt_id v).const_mul (env "v1")).const_add (env "v0")
      rw [eu] at hF
      have k₁ : 0 < env "u1" * (env "v1")⁻¹ * (env "v0" + env "v1" * v) ∨ env "u1" * (env "v1")⁻¹ *
        (env "v0" + env "v1" * v) ≠ 0 ∧ ∃ k : ℤ, env "m" = k := by
        casesm* _ ∧ _
        assumption
      have hR := left_ne_zero_of_mul (k₁.elim (fun h => h.ne') fun h => h.1)
      have k₂ : 0 < env "v0" + env "v1" * v ∨ env "v0" + env "v1" * v ≠ 0 ∧ ∃ k : ℤ, env "m" = k :=
        hr.elim (fun h => .inr ⟨right_ne_zero_of_mul (k₁.elim (fun h => h.ne') fun h => h.1), h⟩)
          fun h => k₁.imp (mul_pos_iff_of_pos_left h).1 fun h' => ⟨right_ne_zero_of_mul h'.1, h'.2⟩
      have k₃ := (RealRule.mul_rpow (RealRule.pos_or_ne_zero_and_int hr hR) k₂).2
      have k₄ := RealRule.rpow_ne_zero hr hR
      have k₅ : (env "v0" + env "v1" * v) ^ env "m" ≠ 0 := by
        rcases k₂ with h | ⟨h, h'⟩
        · exact (Real.rpow_pos_of_pos h _).ne'
        · exact RealRule.rpow_ne_zero (.inl h') h
      refine ⟨fun E hE hx => ?_, by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;> assumption, _, hD, hv1, ?_⟩
      · rw [hx, hE "u0" (by decide) (by decide), hE "u1" (by decide) (by decide), hE "v0" (by decide)
        (by decide), hE "v1" (by decide) (by decide), hE "m" (by decide) (by decide), eu]
        refine ⟨by
          casesm* _ ∧ _
          constructorm* _ ∧ _ <;> first | assumption | exact mul_ne_zero hv1 k₅, ?_⟩
        rw [k₃]
        generalize (env "v0" + env "v1" * v) ^ env "m" = V at *
        field_simp
      · rw [eu, k₃]
        linear_combination -((env "u1" * (env "v1")⁻¹) ^ env "m" * (env "v0" + env "v1" * v) ^ env "m"
          * (env "a" + env "b" * (env "v0" + env "v1" * v) ^ env "n") ^ env "p" * (env "c" + env "d" *
          (env "v0" + env "v1" * v) ^ env "n") ^ env "q" * (env "e" + env "f" * (env "v0" + env "v1" *
          v) ^ env "n") ^ env "r") * inv_mul_cancel₀ hv1)⟩


/-- Affine substitution off the cut of the new variable. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut : CalculusRule := { rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:34"
  offCutComplex := [.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))]
  description := "Affine substitution off the cut of the new variable"
  conditions := [.eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "v1") (.int 0)] }

def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut.heads : List HeadSemantics := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads

/-- Instance: `p = 0`, all other parameters `1`, at `x = 1`. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut.heads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_substitution_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut.heads, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads, AllHeadsHaveMeaning]) (fun E => ?_) fun E => ?_
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    obtain rfl := List.mem_singleton.1 he
    simp only [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hc
    read_rule at hc ⊢
    have hv : env "v1" ≠ 0 := by casesm* _ ∧ _; assumption
    exact ⟨.of_forall (fun _ => trivial), ((HasNonzeroDerivativeNear.var t).const_mul hv).const_add _⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor _ (by decide)
    (fun ρ h => termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ ρ h) (fun ρ => ?_) fun env hc t hF => ?_
  · rw [evalWithPowers_undefinedOnBranchCutsOf, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionAffineDomainOffCut, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "v0" = v0, env "v1" = v1, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "p" = p, env "q" = q, env "r" = r at hc hF ⊢
  casesm* _ ∧ _
  have hq : u0 * v1 = u1 * v0 := by assumption
  have hv : v1 ≠ 0 := by assumption
  have ueq : ∀ x : ℂ, u0 + u1 * x = (u1 * v1⁻¹) * (v0 + v1 * x) := by
    intro x
    field_simp
    linear_combination hq
  have hD : ∀ x : ℂ, HasStrictDerivAt (fun y => v0 + v1 * y) v1 x := fun x => by
    simpa using ((hasStrictDerivAt_id x).const_mul v1).const_add v0
  have hu : u1 * v1⁻¹ ≠ 0 := by
    apply left_ne_zero_of_mul (b := v0 + v1 * t)
    rw [← ueq]
    exact L.pow.ne_zero _ m (by obtain ⟨⟨⟨⟨h, _⟩, _⟩, _⟩, _⟩ := hF.self_of_nhds; exact h)
  obtain ⟨ω, hω⟩ := exists_eventually_pow_eq_const_mul_pow_complex E
    (hD t).hasDerivAt.continuousAt hu (m := m)
    (hF.mono fun x hx => ⟨ueq x, by simp only [hx], hx.2⟩)
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF, hω] with x hx ⟨x0, hm, hmEq⟩
  have hM := L.alg.ne_zero _ _ hm
  refine ⟨⟨hD x, hv⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [hx, hm, mul_ne_zero hv hM, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · rw [hmEq]; field_simp
  · simp only [hx, hm, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · rw [hmEq]; field_simp

/-- Affine substitution with an integral prefactor exponent. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain : CalculusRule := { rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:34"
  description := "Affine substitution with an integral prefactor exponent"
  conditions := [.eq (.app2 .mul (.var "u0") (.var "v1")) (.app2 .mul (.var "u1") (.var "v0")),
    .ne (.var "v1") (.int 0),
    .int (.var "m")] }

def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain.heads : List HeadSemantics := rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads

/-- Instance: `m = 0`, `v0 = v1 = -1`, `a = c = e = 2`, all others `1`, at `x = 0`. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain.heads rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain.heads, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionIntegralAffineDomain, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution]
  have L := InterpretationLaws.complexWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t hF => ?_
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "v0" = v0, env "v1" = v1, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "p" = p, env "q" = q, env "r" = r at hc hF ⊢
  casesm* _ ∧ _
  have hq : u0 * v1 = u1 * v0 := by assumption
  have hv : v1 ≠ 0 := by assumption
  have ueq : ∀ x : ℂ, u0 + u1 * x = (u1 * v1⁻¹) * (v0 + v1 * x) := by
    intro x
    field_simp
    linear_combination hq
  have hD : ∀ x : ℂ, HasStrictDerivAt (fun y => v0 + v1 * y) v1 x := fun x => by
    simpa using ((hasStrictDerivAt_id x).const_mul v1).const_add v0
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, m = j := by assumption
  let ω : ℂ := (u1 * v1⁻¹) ^ j
  refine ⟨ω * v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF] with x hx
  have hU : (PowerExtension.complexWithHeads E).powDefined (u0 + u1 * x) (j : ℂ) := by simp only [hx]
  have x0 := right_ne_zero_of_mul (ueq x ▸ L.pow.ne_zero _ _ hU)
  have hm := L.pow.int_defined _ j x0
  have hmEq : (PowerExtension.complexWithHeads E).pow (u0 + u1 * x) (j : ℂ) =
      ω * (PowerExtension.complexWithHeads E).pow (v0 + v1 * x) (j : ℂ) := by
    simp only [L.pow.pow_int, ueq, mul_zpow, ω]
  have hM := L.alg.ne_zero _ _ hm
  refine ⟨⟨hD x, hv⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [hx, hm, mul_ne_zero hv hM, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · rw [hmEq]; field_simp
  · simp only [hx, hm, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · rw [hmEq]; field_simp

/-- At exponent zero the affine prefactor does not affect the Jacobian. -/
def rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent : CalculusRule := { rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution with
  id := "integration.rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:34"
  conditions := [.eq (.var "m") (.int 0), .ne (.var "v1") (.int 0)] }

private theorem zero_affine_exponent_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.conditions rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.body rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.result rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.integrals rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1) fun env hc t hF => ?_
  simp only [rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent, rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "u0" = u0, env "u1" = u1, env "v0" = v0, env "v1" = v1, env "m" = m,
    env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at hc hF ⊢
  have hv : v1 ≠ 0 := by casesm* _ ∧ _; assumption
  have hm : m = 0 := by casesm* _ ∧ _; assumption
  subst m
  have hD : ∀ x : 𝕜, HasStrictDerivAt (fun y => v0 + v1 * y) v1 x := fun x => by
    simpa using ((hasStrictDerivAt_id x).const_mul v1).const_add v0
  refine ⟨v1⁻¹, fun _ => v1, ?_⟩
  filter_upwards [hF] with x hx
  have hn : P.powDefined (v0 + v1 * x) n := hx.1.1.2.1
  have hz : P.powDefined (v0 + v1 * x) 0 := by
    simpa using L.pow.int_defined _ 0 (L.pow.ne_zero _ _ hn)
  have hzero (u : 𝕜) : P.pow u 0 = 1 := by simpa using L.pow.pow_int u 0
  refine ⟨⟨hD x, hv⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · simp only [hx, hz, hzero, mul_one, hv, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · simp only [hzero, mul_one, one_mul]
  · simp only [hx, hz, and_self, Bool.and_false, Bool.false_eq_true, false_and, not_false_eq_true, or_true]
  · simp only [hzero, one_mul]; field_simp

/-- Instance: `u0 = v1 = 2`, `m = 0`, all other parameters `1`, at `x = 2`. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent_holds_real : rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.HoldsForAllExponents .real := zero_affine_exponent_holds InterpretationLaws.real

/-- The same instance works over ℂ. -/
theorem rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent_holds_complex : rubi01_01_03_06Rule038LinearPowerTimesThreePowersOfBinomialInLinearSubstitutionZeroAffineExponent.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| zero_affine_exponent_holds InterpretationLaws.complex

end OSR.Rubi
