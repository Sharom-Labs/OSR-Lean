module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRule016
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.LinearCombinationPowerFactor
import OSR.Toolkit.LogarithmFactor

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: a locally constant factor in a logarithm

RUBI substitutes one term for another in the result; they differ by a factor that does not change
with `x` near a point off the branch cuts (`OSR.Toolkit.quotient_factor_eventually_const`).  The integral that remains has
this factor written out. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Where the integrand has a value, so do its two powers. -/
theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_powers_defined_of_integrand_defined (I : FieldInterpretation 𝕜) (P : PowerExtension I) (ρ : String → 𝕜) (h : DefinedWithPowers I P ρ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body) :
    P.powDefined (ρ "u0" + ρ "u1" * ρ "x") (ρ "n") ∧ P.powDefined (ρ "v0" + ρ "v1" * ρ "x") (ρ "mn") := by
  simp only [rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or, true_and] at h
  tauto

/-- The new integrand has the value of the old one, wherever `(u/v)^n` has a value too. -/
theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_integrand_of_residual_integral_eq_integrand (L : InterpretationLaws I P) (ρ : String → 𝕜) (h : DefinedWithPowers I P ρ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body)
    (hn : ρ "n" + ρ "mn" = 0)
    (d2 : P.powDefined ((ρ "u0" + ρ "u1" * ρ "x") * (ρ "v0" + ρ "v1" * ρ "x")⁻¹) (ρ "n")) :
    DefinedWithPowers I P ρ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals.head!.2 ∧
      evalWithPowers I P ρ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals.head!.2 = evalWithPowers I P ρ rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body := by
  simp only [rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, List.head!, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, L.pow.pow_neg_one, Int.cast_neg,
    Int.cast_one, Int.reduceNeg, true_and, and_true, ne_eq, Expr.closed, Bool.false_eq_true, false_and,
    false_or] at h ⊢
  have hm : P.powDefined (ρ "v0" + ρ "v1" * ρ "x") (ρ "mn") := by tauto
  obtain ⟨d1, e1⟩ := L.pow_mul_pow_neg hm
  obtain ⟨-, e2⟩ := L.pow_mul_pow_neg d2
  have hv := L.pow.ne_zero _ _ hm
  rw [show -1 * ρ "mn" = ρ "n" by linear_combination -hn] at d1 e1
  generalize (ρ "v0" + ρ "v1" * ρ "x") = v at *
  generalize (ρ "u0" + ρ "u1" * ρ "x") = u at *
  have n1 : P.pow v (ρ "n") ≠ 0 := fun h0 => by simp [h0] at e1
  have n2 : P.pow (u * v⁻¹) (ρ "n") ≠ 0 := fun h0 => by simp [h0] at e2
  have e3 : P.pow v (ρ "mn") = (P.pow v (ρ "n"))⁻¹ :=
    eq_inv_of_mul_eq_one_left e1
  have k : ρ "e" * (P.pow u (ρ "n") * (P.pow v (ρ "n") * P.pow (u * v⁻¹) (ρ "n"))⁻¹) *
      P.pow (u * v⁻¹) (ρ "n") = ρ "e" * P.pow u (ρ "n") * P.pow v (ρ "mn") := by
    rw [e3]
    generalize P.pow (u * v⁻¹) (ρ "n") = q at n2
    field_simp
  have n3 : P.powDefined (P.pow v (ρ "n") * P.pow (u * v⁻¹) (ρ "n")) (-1) := by
    simpa using L.pow.int_defined _ (-1) (mul_ne_zero n1 n2)
  have n4 : P.powDefined v (-1) := by simpa using L.pow.int_defined _ (-1) hv
  rw [k]
  tauto

theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.heads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.heads], fun E _ => reductionHoldsForAllExponents_of_equal_integrands (by decide)
    fun env hc v hF => ?_⟩
  have h1 := hc _ List.mem_cons_self
  simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] at h1
  change DefinedWithPowers _ _ (Function.update env "x" v) _ at hF
  refine rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_integrand_of_residual_integral_eq_integrand (.realWithHeads E) (Function.update env "x" v) hF (by simpa using h1) ?_
  obtain ⟨h2, h3⟩ := rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_powers_defined_of_integrand_defined _ _ _ hF
  simp only [String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    PowerExtension.realWithHeads] at h2 h3 ⊢
  generalize env "u0" + env "u1" * v = a at *
  generalize env "v0" + env "v1" * v = b at *
  have ha : a ≠ 0 := h2.elim (fun h => ne_of_gt h) (·.1)
  have hb : b ≠ 0 := h3.elim (fun h => ne_of_gt h) (·.1)
  rcases h2 with h2 | ⟨-, k, hk⟩
  · rcases h3 with h3 | ⟨-, k, hk⟩
    · exact .inl (by positivity)
    · exact .inr ⟨mul_ne_zero ha (inv_ne_zero hb), -k, by push_cast; linear_combination h1 - hk⟩
  · exact .inr ⟨mul_ne_zero ha (inv_ne_zero hb), k, hk⟩

/-- Over ℂ the points where `u/v` is a negative real number are left out. -/
theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.offCutComplex := by
  intro env hc t ht
  have h1 : ∀ᶠ v in 𝓝 t, env "v0" + env "v1" * v ≠ 0 := ht.mono fun v hv => by
    simpa using (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ (rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_powers_defined_of_integrand_defined _ _ _ hv).2
  have hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) (.app2 .mul (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))
        (.pow (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))) (.int (-1)))) :=
    h1.mono fun v hv => by simp [DefinedWithPowers, evalWithPowers, hv]
  have h2 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have h3 : env "u1" * env "v0" + -(env "u0" * env "v1") ≠ 0 ∨
      (env "u1" * (env "v1")⁻¹ ∈ Complex.slitPlane ∧ env "v1" ≠ 0 ∨ env "u0" * (env "v0")⁻¹ ∈ Complex.slitPlane ∧ env "v0" ≠ 0) := by
    have key : ∀ u v : String, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        env (.offCutComplex (.app2 .mul (.var u) (.pow (.var v) (.int (-1))))) → env u * (env v)⁻¹ ∈ Complex.slitPlane ∧ env v ≠ 0 := fun u v h => by
      obtain ⟨-, h⟩ := off_cut_of_offCutComplex (hE OSR.Heads.offCutComplex (by simp [rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.heads]) _ rfl) h
      simp only [evalWithPowers, Int.cast_neg, Int.cast_one, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at h
      exact ⟨h, fun h0 => by simp [h0] at h⟩
    refine h2.imp (fun h => ?_) (Or.imp (key _ _) (key _ _))
    simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using h
  by_cases h4 : env "u1" * env "v0" + -(env "u0" * env "v1") = 0
  · have h5 : ∃ c ∈ Complex.slitPlane, ∀ v, env "v0" + env "v1" * v ≠ 0 →
        (env "u0" + env "u1" * v) * (env "v0" + env "v1" * v)⁻¹ = c := by
      rcases h3.resolve_left (not_not.2 h4) with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> refine ⟨_, h5, fun v h9 => ?_⟩ <;>
        rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_eq_div_iff h9 h6]
      · linear_combination -h4
      · linear_combination v * h4
    obtain ⟨c, h5, h6⟩ := h5
    refine Filter.Eventually.frequently (eventually_eventually_nhds.2 ?_)
    filter_upwards [ht, hd, h1] with v h7 h8 h9
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨h7, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    refine ⟨h8, ?_⟩
    simp only [evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
      Function.update_self, Int.cast_neg, Int.cast_one, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one]
    rwa [h6 v h9]
  · have h5 : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
        [.ne (.app2 .add (.app2 .mul (.var "u1") (.var "v0")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "u0"))
          (.var "v1"))) (.int 0)] rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.offCutComplex := by
      refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t ht e he => ?_
      obtain rfl := List.mem_singleton.1 he
      have h1 : ∀ᶠ v in 𝓝 t, env "v0" + env "v1" * v ≠ 0 := ht.mono fun v hv => by
        simpa using (InterpretationLaws.complexWithHeads E).pow.ne_zero _ _ (rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_powers_defined_of_integrand_defined _ _ _ hv).2
      have h2 := hc _ List.mem_cons_self
      simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] at h2
      refine ⟨h1.mono fun v hv => by simp [DefinedWithPowers, evalWithPowers, hv], (HasNonzeroDerivativeNear.mul_inv_linear (a := env "u0")
        (by simpa using h2) h1).congr fun v => ?_⟩
      simp [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one]
    exact h5 env (by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] using h4) t ht

theorem rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.heads rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.heads], fun E hE => ⟨rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_branch_cuts_thin_complex E hE, reductionHoldsForAllExponents_of_equal_integrands (by decide)
    fun env hc v hF => ?_⟩⟩
  have h1 := hc _ List.mem_cons_self
  simp [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers] at h1
  obtain ⟨hF, hs⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF
  have h2 := (hs _ List.mem_cons_self).2
  simp only [evalWithPowers, Int.cast_neg, Int.cast_one, (InterpretationLaws.complexWithHeads E).pow.pow_neg_one] at h2
  exact ⟨(rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_integrand_of_residual_integral_eq_integrand (.complexWithHeads E) (Function.update env "x" v) hF (by simpa using h1) (.inl h2)).1,
    (rubi03_02_02Rule016FunctionTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_integrand_of_residual_integral_eq_integrand (.complexWithHeads E) (Function.update env "x" v) hF (by simpa using h1) (.inl h2)).2.trans (evalWithPowers_undefinedOnBranchCutsOf _ _).symm⟩

end

end OSR.Rubi
