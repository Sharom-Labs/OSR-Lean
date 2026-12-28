import OSR.FractionalPower.PrincipalValues.InverseFunctionsOfConstants
import OSR.FractionalPower.PrincipalValues.Statement
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRelaxedRootNormalization

/-!
Principal values: roots of constants have a value on the cut, roots that contain `x` do not, and two statements
that are false with the wider reading.
-/

namespace OSRTest.PrincipalValues

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private def Strict : (String → ℂ) → Expr → Prop := DefinedWithPowers FieldInterpretation.complex PowerExtension.complex

private def OffCuts : List String → (String → ℂ) → Expr → Prop :=
  HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex

private def rootOf (e : Expr) : Expr := .app2 .root e (.int 2)

theorem root_neg_four : ComplexFunctions.sqrt (-4) = 2 * Complex.I := by
  rw [ComplexFunctions.sqrt, show (-4 : ℂ) = (2 * Complex.I) ^ 2 by rw [mul_pow, Complex.I_sq]; norm_num]
  refine Complex.pow_cpow_ofNat_inv (n := 2) ?_ ?_ <;>
    rw [show (2 : ℂ) * Complex.I = ((2 : ℝ) : ℂ) * Complex.I by norm_num, Complex.arg_real_mul _ two_pos, Complex.arg_I]
  · linarith [Real.pi_pos]

/-- `√(-4)` had no value; now it has the value `2 i`. -/
theorem constant_root_has_value (env : String → ℂ) : ¬Strict env (rootOf (.int (-4))) ∧ OffCuts ["x"] env (rootOf (.int (-4))) ∧
    evalWithPowers FieldInterpretation.complex PowerExtension.complex env (rootOf (.int (-4))) = 2 * Complex.I := by
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by simp)
  refine ⟨fun h => ?_, ?_, ?_⟩
  · simp only [Strict, rootOf, DefinedWithPowers, evalWithPowers] at h
    have := h.2.2.2
    rcases this with h | h
    · simp [Complex.slitPlane] at h; norm_num at h
    · norm_num at h
  · simpa [OffCuts, rootOf, HasValueOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers] using h2
  · simp only [rootOf, evalWithPowers, Int.cast_neg, Int.cast_ofNat]
    exact root_neg_four

/-- `√x` still leaves the point `x = -4` out. -/
theorem varying_root_stays_off_cut (env : String → ℂ) (h : env "x" = -4) : ¬OffCuts ["x"] env (rootOf (.var "x")) := fun k => by
  simp only [OffCuts, rootOf, HasValueOffCuts, evalWithPowers, h, show Expr.variesWith ["x"] (.var "x") = true by decide] at k
  rcases k.2.2.2 with k | k
  · simp [Complex.slitPlane] at k; norm_num at k
  · norm_num at k

/-- The principal root jumps at `-4`, so no rule can claim a derivative of it there: a rule that gave `√x` a value
at `x = -4` would be false. -/
theorem not_continuousAt_root : ¬ContinuousAt ComplexFunctions.sqrt (-4) := fun h => by
  have e : Tendsto (fun n : ℕ => (-4 : ℂ) + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I) atTop (𝓝 (-4)) := by
    have := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa using (this.mul_const Complex.I).const_add (-4)
  have e' := (Complex.continuous_conj.tendsto _).comp e
  rw [show (starRingEnd ℂ) (-4) = -4 by simpa using Complex.conj_ofReal (-4)] at e'
  have h1 := (Complex.continuous_conj.tendsto _).comp (h.tendsto.comp e)
  have h2 := h.tendsto.comp e'
  have h3 := tendsto_nhds_unique (h1.congr fun n => ?_) h2
  · rw [root_neg_four] at h3
    have := congrArg Complex.im h3
    norm_num at this
  · have ha : ((-4 : ℂ) + (1 / ((n : ℝ) + 1) : ℝ) * Complex.I).arg ≠ Real.pi := fun h => by
      have h := (Complex.arg_eq_pi_iff.1 h).2
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      simp at h; norm_cast at h
    have := Complex.conj_cpow _ (2 : ℂ)⁻¹ ha
    rw [show (starRingEnd ℂ) (2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ by simpa using Complex.conj_ofReal (2 : ℝ)⁻¹] at this
    exact this.symm

open OSR.Rubi in
/-- **False with the wider reading**: the condition `b ≠ 0 or (-a)^(1/4) is defined` says that `-a - b x²` is not
constantly on the cut.  With `a = 1`, `b = 0` it is, no point is left, and the cut is not thin. -/
theorem not_holds_with_principal_values :
    ¬rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.HoldsForAllExponentsWithHeads
      rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.heads .complex := fun h => by
  have hE : HeadInterpretation.Admits (Toolkit.functionsEqualOne ℂ) HeadSemantics.complex
      rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.heads := fun _ h => by cases h
  let env : String → ℂ := fun n => if n = "b" ∨ n = "d" then 0 else 1
  have ha : env "a" = 1 := by simp [env]
  have hb : env "b" = 0 := by simp [env]
  have hc : env "c" = 1 := by simp [env]
  have hd : env "d" = 0 := by simp [env]
  have hv : rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.varyingVariables = ["x", "I1"] := by decide
  have half : ¬∃ k : ℤ, (2 : ℂ)⁻¹ = k := fun ⟨k, hk⟩ => by
    have : (1 : ℂ) = 2 * k := by rw [← hk]; norm_num
    norm_cast at this; omega
  have h1 := (h.2 _ hE).1 (by decide)
  rw [hv] at h1
  have conditions : ∀ c ∈ rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.conditions,
      ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads (Toolkit.functionsEqualOne ℂ)) .complex env c := fun c hm => by
    simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, List.mem_singleton] at hm
    subst hm
    refine .inr ?_
    simp [ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList, ha, PrincipalDomain.complex]
  have integrand : ∀ v : ℂ, HasValueOffCuts _ (PowerExtension.complexWithHeads (Toolkit.functionsEqualOne ℂ)) .complex ["x", "I1"]
      (Function.update env "x" v) rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers.body := fun v => by
    simp [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting,
      HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList, ha, hb, hc, hd]
    exact ⟨.inr (.inl (by simp)), .inl fun h => by simpa using (Complex.cpow_eq_zero_iff _ _).1 h⟩
  obtain ⟨s, hs⟩ := (h1 env conditions 0 (Eventually.of_forall integrand)).exists
  have h2 := hs.self_of_nhds
  simp only [rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewritingIndependentCoefficients.withDefinedPowers, rubi01_01_02_07Rule051OneOverProductOfLinearAndFourthRootOfQuadraticBinomialRewriting, undefinedOnBranchCutsOf, HasValueOffCuts, evalWithPowers, Expr.closed] at h2
  have h3 := h2.2.2.2.2
  simp only [Expr.variesWith, Expr.varList, List.any_append, List.any_cons, List.any_nil] at h3
  simp [ha, hb, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.slitPlane, half] at h3
  rcases h3 with ⟨n, hn⟩ | h3
  · exact half ⟨n, (intValue?_eq_some_iff _ _).1 hn⟩
  · exact absurd h3 (by norm_num)

/-! ## Inverse functions of constants -/

private def HasPrincipalValue (o : UnaryOperation) (e : Expr) : Prop := OffCuts ["x"] (fun _ => 2 * Complex.I) (.app1 o e)

/-- `arcsin 2`, `arccosh (-1)`, `arctan (2 i)`, and `ln (-1)` have a value. The variable `c` is `2 i`. -/
theorem constants_on_cuts_have_values : HasPrincipalValue .arcsin (.int 2) ∧ HasPrincipalValue .arccosh (.int (-1)) ∧ HasPrincipalValue .arctan (.var "c") ∧
    HasPrincipalValue .ln (.int (-1)) := by
  have h : 1 + (2 * Complex.I) ^ 2 ≠ 0 := by rw [mul_pow, Complex.I_sq]; norm_num
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [HasPrincipalValue, OffCuts, HasValueOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers,
      FieldInterpretation.complex, h]

/-- `x = 2 i` stays off the cut of `arctan`, because `arctan x` jumps there. -/
theorem varying_argument_stays_off_cut : ¬HasPrincipalValue .arctan (.var "x") := fun h => by
  have h := h.2
  simp only [show Expr.variesWith ["x"] (.var "x") = true by decide, evalWithPowers] at h
  change 1 + (2 * Complex.I) ^ 2 ∈ Complex.slitPlane at h
  rw [mul_pow, Complex.I_sq] at h
  norm_num [Complex.slitPlane] at h

/-- `arctan i`, `arctanh 1`, and `ln 0` have no value. -/
theorem poles_have_no_value : ¬OffCuts ["x"] (fun _ => Complex.I) (.app1 .arctan (.var "c")) ∧ ¬HasPrincipalValue .arctanh (.int 1) ∧
    ¬HasPrincipalValue .ln (.int 0) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [HasPrincipalValue, OffCuts, HasValueOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex, evalWithPowers,
      FieldInterpretation.complex]

/-- `arctan` is odd, also on its cuts: `arctan (-2 i)` has the real part `-π / 2`, and `arctan (2 i)` the real part `π / 2`. -/
theorem arctan_is_odd : ComplexFunctions.arctan (-(2 * Complex.I)) = -ComplexFunctions.arctan (2 * Complex.I) ∧
    (ComplexFunctions.arctan (-(2 * Complex.I))).re = -(Real.pi / 2) := by
  refine ⟨ComplexFunctions.arctan_neg _, ?_⟩
  rw [ComplexFunctions.arctan_neg_two_mul_I]
  rw [Complex.sub_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_I_re, Complex.div_ofNat_im,
    Complex.ofReal_im]
  ring

end OSRTest.PrincipalValues
