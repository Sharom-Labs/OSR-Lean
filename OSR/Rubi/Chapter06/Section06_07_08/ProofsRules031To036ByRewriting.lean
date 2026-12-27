module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules011To048ByRewriting
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules031To036WithPowersOfCothOrTanhOfLinearInLogByRewriting
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: `tanh^p` and `coth^p` in terms of powers of `x`, for every `p`

With `Z = e^(2 d (a + b ln x))`, `tanh = (-1 + Z) / (1 + Z)` and `coth = (-1 - Z) / (1 - Z)`.  The numbers
`-1 + z` and `1 + z` have the same imaginary part, so their arguments differ by less than `π` where
`-1 + z` is not on the branch cut: the power of the quotient is the quotient of the powers, and no
locally constant factor is needed. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The arguments of `-1 + z` and `1 + z` differ by less than `π`. -/
theorem Section06_07_08.sub_one_div_add_one_cpow {z : ℂ} (h : -1 + z ∈ Complex.slitPlane) :
    1 + z ∈ Complex.slitPlane ∧ (-1 + z) * (1 + z)⁻¹ ∈ Complex.slitPlane ∧
      ∀ p : ℂ, ((-1 + z) * (1 + z)⁻¹) ^ p = (-1 + z) ^ p * ((1 + z) ^ p)⁻¹ := by
  have h1 : 1 + z ∈ Complex.slitPlane := by
    rcases h with h | h
    · exact .inl (by simp at h ⊢; linarith)
    · exact .inr (by simpa using h)
  have h0 := Complex.slitPlane_ne_zero h
  have h2 := Complex.slitPlane_ne_zero h1
  have hw := Complex.slitPlane_arg_ne_pi h1
  have ha : (-1 + z).arg + ((1 + z)⁻¹).arg ∈ Set.Ioo (-Real.pi) Real.pi := by
    rw [Complex.arg_inv, ite_eq_right hw]
    have a1 := Complex.neg_pi_lt_arg (-1 + z)
    have a2 := lt_of_le_of_ne (Complex.arg_le_pi (-1 + z)) (Complex.slitPlane_arg_ne_pi h)
    have b1 := Complex.neg_pi_lt_arg (1 + z)
    have b2 := lt_of_le_of_ne (Complex.arg_le_pi (1 + z)) hw
    have him : (-1 + z).im = (1 + z).im := by simp
    rcases lt_trichotomy (1 + z).im 0 with hi | hi | hi
    · have c1 := Complex.arg_neg_iff.2 hi
      have c2 := Complex.arg_neg_iff.2 (him ▸ hi)
      constructor <;> linarith
    · have c1 : (1 + z).arg = 0 := Complex.arg_eq_zero_iff.2
        ⟨(h1.resolve_right (not_not.2 hi)).le, hi⟩
      constructor <;> linarith
    · have c1 := Complex.arg_nonneg_iff.2 hi.le
      have c2 := Complex.arg_nonneg_iff.2 (him ▸ hi.le)
      constructor <;> linarith
  refine ⟨h1, ?_, fun p => ?_⟩
  · rw [Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, mul_ne_zero h0 (inv_ne_zero h2)⟩
    rw [Complex.arg_mul h0 (inv_ne_zero h2) ⟨ha.1, ha.2.le⟩]
    exact ha.2.ne
  · rw [Complex.mul_cpow ⟨ha.1, ha.2.le⟩, Complex.inv_cpow _ _ hw]

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem Section06_07_08.exp_mul_pow_eq_exp_sq (fc : TrigAndExpLaws I) {v : 𝕜} (h : HasExponentialPowers I P v) (a b d : 𝕜) :
    I.exp (2 * a * d) * P.pow v (2 * b * d) = I.exp (d * (a + b * I.ln v)) ^ 2 := by
  rw [(h.2 _).2, ← fc.exp_add, ← exp_two_mul fc]
  congr 1
  ring

theorem Section06_07_08.hasNonzeroDerivativeNear_neg_one_add_mul_exp_sq {E : HeadInterpretation ℂ} {f : ℂ → ℂ} {ε a b d t : ℂ} (hε : ε ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (ht : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane)
    (h : ∀ v ∈ Complex.slitPlane, f v = -1 + ε * (FieldInterpretation.complex.withHeadInterpretation E).exp
      (d * (a + b * (FieldInterpretation.complex.withHeadInterpretation E).ln v)) ^ 2) : HasNonzeroDerivativeNear t f :=
  ⟨_, nhdsWithin_le_nhds <| (eventually_eventually_nhds.2 ht).mono fun v hv =>
    have h0 := Complex.slitPlane_ne_zero hv.self_of_nhds
    have h1 := ((TrigAndExpLaws.complexWithHeads E).exp _).comp v
      ((((Complex.hasDerivAt_log hv.self_of_nhds).const_mul b).const_add a).const_mul d)
    ⟨((((h1.fun_pow 2).const_mul ε).const_add (-1))).congr_of_eventuallyEq (hv.mono h), by
      simpa [hε, hb, hd] using ⟨Complex.exp_ne_zero _, h0⟩⟩⟩

/-- The integrals of two functions with the same values. -/
theorem Section06_07_08.reductionHoldsForAllExponents_of_eq_integrand {cs : List Condition} {F G : Expr}
    (h : ∀ (env : String → 𝕜) (v : 𝕜), DefinedWithPowers I P (Function.update env "x" v) F →
      DefinedWithPowers I P (Function.update env "x" v) G ∧
        evalWithPowers I P (Function.update env "x" v) G = evalWithPowers I P (Function.update env "x" v) F) :
    ReductionHoldsForAllExponents I P "x" cs F (.var "I1") [("I1", G)] := by
  intro env _ t hF
  have h1 := hF.mono fun v hv => (h env v hv).1
  simp only [List.mem_singleton, forall_eq]
  refine ⟨h1, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  rw [← (h env t hF.self_of_nhds).2]
  simpa [evalWithPowers, assignmentWithIntegralValues] using hΦ

/-- The integrals of two functions with the same values off the cuts `es`. -/
theorem Section06_07_08.reductionHoldsForAllExponents_of_eq_integrand_off_cuts {E : HeadInterpretation ℂ} {cs : List Condition} {F G : Expr} {es : List Expr}
    (h : ∀ (env : String → ℂ) (v : ℂ),
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F →
      (∀ e ∈ es, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) e ∈
        Complex.slitPlane) →
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) G ∧
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) G =
          evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs (undefinedOnBranchCutsOf F es) (.var "I1")
      [("I1", G)] :=
  reductionHoldsForAllExponents_of_eq_integrand fun env v hv => by
    obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    exact h env v h1 fun e he => (h2 e he).2

theorem Section06_07_08.tanh_eq_exp_sq_quotient (fc : TrigAndExpLaws I) (u : 𝕜) (h : 1 + 1 * I.exp u ^ 2 ≠ 0) : I.fn .cosh u ≠ 0 ∧
    I.fn .tanh u = (-1 + 1 * I.exp u ^ 2) * (1 + 1 * I.exp u ^ 2)⁻¹ := by
  have hE := fc.exp_ne u
  have hc : I.fn .cosh u = (1 + 1 * I.exp u ^ 2) * ((I.exp u)⁻¹ * 2⁻¹) := by rw [fc.cosh_exp]; field_simp; ring
  refine ⟨by rw [hc]; exact mul_ne_zero h (mul_ne_zero (inv_ne_zero hE) (by norm_num)), ?_⟩
  rw [fc.tanh_eq, hc, fc.sinh_exp]
  field_simp
  ring

theorem Section06_07_08.coth_eq_exp_sq_quotient (fc : TrigAndExpLaws I) (u : 𝕜) (h : 1 + (-1) * I.exp u ^ 2 ≠ 0) : I.fn .sinh u ≠ 0 ∧
    I.fn .coth u = (-1 + (-1) * I.exp u ^ 2) * (1 + (-1) * I.exp u ^ 2)⁻¹ := by
  have hE := fc.exp_ne u
  have hc : I.fn .sinh u = (1 + (-1) * I.exp u ^ 2) * (-(I.exp u)⁻¹ * 2⁻¹) := by rw [fc.sinh_exp]; field_simp; ring
  refine ⟨by rw [hc]; exact mul_ne_zero h (mul_ne_zero (neg_ne_zero.2 (inv_ne_zero hE)) (by norm_num)), ?_⟩
  rw [fc.coth_eq, hc, fc.cosh_exp]
  field_simp
  ring

theorem rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.conditions rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.body rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_neg_one_add_mul_exp_sq (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.exp_mul_pow_eq_exp_sq fc hv]
    simp [evalWithPowers]

theorem rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.heads rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine Section06_07_08.reductionHoldsForAllExponents_of_eq_integrand_off_cuts fun env v h1 h2 => ?_
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v :=
    .complex (by simpa [evalWithPowers] using h2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have he := Section06_07_08.exp_mul_pow_eq_exp_sq fc hv (env "a") (env "b") (env "d")
  have h3 : -1 + 1 * (FieldInterpretation.complex.withHeadInterpretation E).exp (env "d" * (env "a" + env "b" *
      (FieldInterpretation.complex.withHeadInterpretation E).ln v)) ^ 2 ∈ Complex.slitPlane := by
    rw [← he]; simpa [evalWithPowers] using h2 _ List.mem_cons_self
  obtain ⟨h4, h5, h6⟩ := Section06_07_08.sub_one_div_add_one_cpow h3
  have h7 := Section06_07_08.tanh_eq_exp_sq_quotient fc _ (Complex.slitPlane_ne_zero h4)
  simp [rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, K.pow_neg_one, he, h7.2] at h1 ⊢
  simp only [one_mul] at h3 h4 h6
  have d3 : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := .inl h3
  have d4 : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := .inl h4
  have h8 := (PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ d4
  exact ⟨⟨⟨(hv.2 _).1, d3⟩, ⟨(hv.2 _).1, d4⟩, .inl h8⟩, (h6 _).symm⟩

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting.conditions rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting.body rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_neg_one_add_mul_exp_sq (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.exp_mul_pow_eq_exp_sq fc hv]
    simp [evalWithPowers]

theorem rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting.heads rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine Section06_07_08.reductionHoldsForAllExponents_of_eq_integrand_off_cuts fun env v h1 h2 => ?_
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v :=
    .complex (by simpa [evalWithPowers] using h2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have he := Section06_07_08.exp_mul_pow_eq_exp_sq fc hv (env "a") (env "b") (env "d")
  have h3 : -1 + (-1) * (FieldInterpretation.complex.withHeadInterpretation E).exp (env "d" * (env "a" + env "b" *
      (FieldInterpretation.complex.withHeadInterpretation E).ln v)) ^ 2 ∈ Complex.slitPlane := by
    rw [← he]; simpa [evalWithPowers] using h2 _ List.mem_cons_self
  obtain ⟨h4, h5, h6⟩ := Section06_07_08.sub_one_div_add_one_cpow h3
  have h7 := Section06_07_08.coth_eq_exp_sq_quotient fc _ (Complex.slitPlane_ne_zero h4)
  simp [rubi06_07_08Rule032PowerOfCothOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, K.pow_neg_one, he, h7.2] at h1 ⊢
  simp only [neg_one_mul] at h3 h4 h6
  have d3 : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := .inl h3
  have d4 : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := .inl h4
  have h8 := (PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ d4
  exact ⟨⟨⟨(hv.2 _).1, d3⟩, ⟨(hv.2 _).1, d4⟩, .inl h8⟩, (h6 _).symm⟩

theorem rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.conditions rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.body rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_neg_one_add_mul_exp_sq (E := E) (ε := 1) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.exp_mul_pow_eq_exp_sq fc hv]
    simp [evalWithPowers]

theorem rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.heads rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine Section06_07_08.reductionHoldsForAllExponents_of_eq_integrand_off_cuts fun env v h1 h2 => ?_
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v :=
    .complex (by simpa [evalWithPowers] using h2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have he := Section06_07_08.exp_mul_pow_eq_exp_sq fc hv (env "a") (env "b") (env "d")
  have h3 : -1 + 1 * (FieldInterpretation.complex.withHeadInterpretation E).exp (env "d" * (env "a" + env "b" *
      (FieldInterpretation.complex.withHeadInterpretation E).ln v)) ^ 2 ∈ Complex.slitPlane := by
    rw [← he]; simpa [evalWithPowers] using h2 _ List.mem_cons_self
  obtain ⟨h4, h5, h6⟩ := Section06_07_08.sub_one_div_add_one_cpow h3
  have h7 := Section06_07_08.tanh_eq_exp_sq_quotient fc _ (Complex.slitPlane_ne_zero h4)
  simp [rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, K.pow_neg_one, he, h7.2] at h1 ⊢
  simp only [one_mul] at h3 h4 h6
  have d3 : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := .inl h3
  have d4 : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := .inl h4
  have h8 := (PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ d4
  exact ⟨⟨⟨h1.1, (hv.2 _).1, d3⟩, ⟨(hv.2 _).1, d4⟩, .inl h8⟩, (mul_assoc _ _ _).trans (congrArg _ (h6 _).symm)⟩

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting.conditions rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting.body rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting.offCutComplex := by
  refine branchCutsAreThin_cons (branchCutsAreThin_of_moves (by decide)) (branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_)
  obtain rfl := List.mem_singleton.1 he
  have fc := TrigAndExpLaws.complexWithHeads E
  have hs : ∀ᶠ v in 𝓝 t, v ∈ Complex.slitPlane := hF.mono fun v hv => by
    simpa [DefinedWithPowers, evalWithPowers] using ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv).2
  simp [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine ⟨hs.mono fun v h => ?_, Section06_07_08.hasNonzeroDerivativeNear_neg_one_add_mul_exp_sq (E := E) (ε := (-1)) (a := env "a") (by norm_num) hcs.2 hcs.1 hs
    fun v h => ?_⟩
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    simp [DefinedWithPowers, evalWithPowers, hv.2]
  · have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v := .complex h
    rw [← Section06_07_08.exp_mul_pow_eq_exp_sq fc hv]
    simp [evalWithPowers]

theorem rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting.heads rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting.heads], fun E _ => ⟨rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting_branch_cuts_thin_complex E, ?_⟩⟩
  refine Section06_07_08.reductionHoldsForAllExponents_of_eq_integrand_off_cuts fun env v h1 h2 => ?_
  have fc := TrigAndExpLaws.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hv : Section06_07_08.HasExponentialPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v :=
    .complex (by simpa [evalWithPowers] using h2 _ (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
  have he := Section06_07_08.exp_mul_pow_eq_exp_sq fc hv (env "a") (env "b") (env "d")
  have h3 : -1 + (-1) * (FieldInterpretation.complex.withHeadInterpretation E).exp (env "d" * (env "a" + env "b" *
      (FieldInterpretation.complex.withHeadInterpretation E).ln v)) ^ 2 ∈ Complex.slitPlane := by
    rw [← he]; simpa [evalWithPowers] using h2 _ List.mem_cons_self
  obtain ⟨h4, h5, h6⟩ := Section06_07_08.sub_one_div_add_one_cpow h3
  have h7 := Section06_07_08.coth_eq_exp_sq_quotient fc _ (Complex.slitPlane_ne_zero h4)
  simp [rubi06_07_08Rule036XPowerTimesPowerOfCothOfLinearInLogRewriting, DefinedWithPowers, evalWithPowers, K.pow_neg_one, he, h7.2] at h1 ⊢
  simp only [neg_one_mul] at h3 h4 h6
  have d3 : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := .inl h3
  have d4 : (PowerExtension.complexWithHeads E).powDefined _ (env "p") := .inl h4
  have h8 := (PowerAlgebraLaws.complex_with_heads E).ne_zero _ _ d4
  exact ⟨⟨⟨h1.1, (hv.2 _).1, d3⟩, ⟨(hv.2 _).1, d4⟩, .inl h8⟩, (mul_assoc _ _ _).trans (congrArg _ (h6 _).symm)⟩

theorem rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.heads rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule031PowerOfTanhOfLinearInLogRewriting_holds_of_laws (LogarithmLaws.realWithHeads E)⟩

theorem rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.heads rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting.heads], fun E _ => rubi06_07_08Rule035XPowerTimesPowerOfTanhOfLinearInLogRewriting_holds_of_laws (LogarithmLaws.realWithHeads E)⟩

end

end OSR.Rubi
