module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules010To081
import OSR.Rubi.Stated.Common

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

/-- The value of the integrand and of the derivative of the result agree: the
computation shared by ℝ and ℂ, with `P = F^a`, `s = √(b ln F)`, `q = √π`, and
`e = exp ((b ln F) (c + d t)²)`. -/
theorem Section02_03.erfi_derivative_algebraic_identity {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {P s q d e : 𝕜} (hs : s ≠ 0)
    (hq : q ≠ 0) (hd : d ≠ 0) :
    P * q * (2 / q * e * (d * s)) * (2 * d * s)⁻¹ = P * e := by
  field_simp

theorem rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm_allHeadsHaveMeaning_real : AllHeadsHaveMeaning HeadSemantics.real rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads, Heads.erfi]

theorem rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm_allHeadsHaveMeaning_complex : AllHeadsHaveMeaning HeadSemantics.complex rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads := by
  simp [AllHeadsHaveMeaning, rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads, Heads.erfi]

theorem rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm .real := by
  refine ⟨rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm_allHeadsHaveMeaning_real, fun E hE => ?_⟩
  have hE' := hE Heads.erfi (by simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at hE'
  have hval : ∀ z, E.head ⟨"rubi1", "Erfi"⟩ [z] = Heads.realErfi z := fun z => (hE' [z]).1
  have hdef : ∀ z, E.headDefined ⟨"rubi1", "Erfi"⟩ [z] := fun z => (hE' [z]).2.2 trivial
  intro env hc t _
  simp only [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    true_and, Int.cast_zero] at hc
  obtain ⟨⟨⟨hF, -, h0⟩, hs0⟩, hd⟩ := hc
  have hpos : 0 < env "b" * Real.log (env "F") :=
    h0.lt_of_ne fun h => hs0 (by rw [← h]; simp)
  have hs : √(env "b" * Real.log (env "F")) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hq : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have htwo : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hneg : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
  · simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, hF, hdef, htwo, hneg, hpos.le, Real.pi_pos.le, hd, hs]
  · have hu : HasDerivAt (fun v : ℝ => (env "c" + env "d" * v) * √(env "b" * Real.log (env "F")))
        (env "d" * √(env "b" * Real.log (env "F"))) t := by
      simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")).mul_const
        (√(env "b" * Real.log (env "F")))
    have h := (((Heads.hasDerivAt_realErfi _).comp t hu).const_mul
      (env "F" ^ env "a" * √Real.pi)).mul_const
        (2 * env "d" * √(env "b" * Real.log (env "F")))⁻¹
    rw [Section02_03.erfi_derivative_algebraic_identity hs hq hd, mul_pow, Real.sq_sqrt hpos.le,
      Real.rpow_def_of_pos hF, ← Real.exp_add] at h
    convert h using 1
    · funext v
      simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        PowerExtension.realWithHeads, hval, Real.rpow_neg_one, Real.rpow_def_of_pos hF]
    · simp only [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        PowerExtension.realWithHeads, Function.update_self]
      simp [Real.rpow_def_of_pos hF]
      ring_nf

/-- A nonconstant quadratic is not integer-valued near a point. -/
theorem Section02_03.quadratic_not_eventually_int {a b c d t : ℂ} (hb : b ≠ 0) (hd : d ≠ 0) :
    ¬ ∀ᶠ v in 𝓝 t, ∃ k : ℤ, a + b * (c + d * v) ^ 2 = k := by
  intro h
  have hder : ∀ v, HasDerivAt (fun v => a + b * (c + d * v) ^ 2) (2 * b * d * (c + d * v)) v :=
    fun v => by
      have h1 : HasDerivAt (fun v => c + d * v) d v := by
        simpa using ((hasDerivAt_id v).const_mul d).const_add c
      convert ((h1.pow 2).const_mul b).const_add a using 1
      push_cast; ring
  have hloc : ∀ᶠ v in 𝓝 t, 2 * b * d * (c + d * v) = 0 := by
    filter_upwards [h.eventually_nhds] with v hv
    have hc := (hder v).continuousAt.eventually (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨k, hk⟩ := hv.self_of_nhds
    refine (hder v).unique ((hasDerivAt_const v (k : ℂ)).congr_of_eventuallyEq ?_)
    filter_upwards [hv, hc] with w ⟨j, hj⟩ hw
    simp only [hj, hk, dist_eq_norm] at hw ⊢
    rw [← Int.cast_sub, Complex.norm_intCast] at hw
    have : |j - k| < 1 := by exact_mod_cast hw
    rw [Int.abs_lt_one_iff, sub_eq_zero] at this
    rw [this]
  have hlin : ∀ᶠ v in 𝓝 t, c + d * v = 0 := by
    filter_upwards [hloc] with v hv
    exact (mul_eq_zero.1 hv).resolve_left (by simp [hb, hd])
  have h1 : HasDerivAt (fun v => c + d * v) d t := by
    simpa using ((hasDerivAt_id t).const_mul d).const_add c
  exact hd (h1.unique ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq hlin))

theorem rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm .complex := by
  refine ⟨rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm_allHeadsHaveMeaning_complex, fun E hE => ?_⟩
  have hE' := hE Heads.erfi (by simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at hE'
  have hval : ∀ z, E.head ⟨"rubi1", "Erfi"⟩ [z] = Heads.complexErfi z := fun z => (hE' [z]).1
  have hdef : ∀ z, E.headDefined ⟨"rubi1", "Erfi"⟩ [z] := fun z => (hE' [z]).2.2 trivial
  intro env hc t hB
  simp only [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    true_and, Int.cast_zero] at hc
  obtain ⟨⟨⟨hF, -, h0⟩, hs0⟩, hd⟩ := hc
  set w := env "b" * Complex.log (env "F") with hw
  have hw0 : w ≠ 0 := fun h => hs0 (by rw [h]; simp [ComplexFunctions.sqrt])
  have hb : env "b" ≠ 0 := left_ne_zero_of_mul hw0
  have hslit : w ∈ Complex.slitPlane := h0.resolve_right hw0
  have hs2 : ComplexFunctions.sqrt w ^ 2 = w := by simp [ComplexFunctions.sqrt]
  have hs : ComplexFunctions.sqrt w ≠ 0 := fun h => hw0 (by rw [← hs2, h]; simp)
  have hpi : ComplexFunctions.sqrt (Real.pi : ℂ) = (√Real.pi : ℝ) := by
    rw [ComplexFunctions.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hq : ((√Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hpislit : (Real.pi : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using Real.pi_pos)
  have htwo : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hneg : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  -- the integrand is defined near `t`, so `F` is off the cut
  have hFs : env "F" ∈ Complex.slitPlane := by
    by_contra hFn
    refine Section02_03.quadratic_not_eventually_int (a := env "a") (c := env "c") (t := t) hb hd ?_
    filter_upwards [hB] with v hv
    simpa [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, htwo, hFn, hF] using hv
  refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
  · simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, hF, hFs, hdef, htwo, hneg, ← hw, hslit, hpislit,
      hd, hs]
  · have hu : HasDerivAt (fun v : ℂ => (env "c" + env "d" * v) * ComplexFunctions.sqrt w)
        (env "d" * ComplexFunctions.sqrt w) t := by
      simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")).mul_const
        (ComplexFunctions.sqrt w)
    have h := (((Heads.hasDerivAt_complexErfi _).comp t hu).const_mul
      (env "F" ^ env "a" * (√Real.pi : ℝ))).mul_const (2 * env "d" * ComplexFunctions.sqrt w)⁻¹
    rw [Section02_03.erfi_derivative_algebraic_identity hs hq hd, mul_pow, hs2, Complex.cpow_def_of_ne_zero hF,
      ← Complex.exp_add] at h
    convert h using 1
    · funext v
      simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, hval, hpi, ← hw, Complex.cpow_neg_one,
        Complex.cpow_def_of_ne_zero hF]
    · simp only [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, Function.update_self]
      simp [Complex.cpow_def_of_ne_zero hF, hw]
      ring_nf

theorem rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm .complex := by
  refine ⟨rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm_allHeadsHaveMeaning_complex, fun E hE => ⟨fun h => absurd rfl h, (fun _ _ _ _ _ h => by cases h), ?_⟩⟩
  have hE' := hE Heads.erfi (by simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm.heads]) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.erfi] at hE'
  have hval : ∀ z, E.head ⟨"rubi1", "Erfi"⟩ [z] = Heads.complexErfi z := fun z => (hE' [z]).1
  have hdef : ∀ z, E.headDefined ⟨"rubi1", "Erfi"⟩ [z] := fun z => (hE' [z]).2.2 trivial
  intro env hc t _
  simp only [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    true_and, Int.cast_zero] at hc
  obtain ⟨⟨⟨hF, _⟩, hs0⟩, hd⟩ := hc
  set w := env "b" * Complex.log (env "F") with hw
  have hs2 : ComplexFunctions.sqrt w ^ 2 = w := by simp [ComplexFunctions.sqrt]
  have hs : ComplexFunctions.sqrt w ≠ 0 := hs0
  have hpi : ComplexFunctions.sqrt (Real.pi : ℂ) = (√Real.pi : ℝ) := by
    rw [ComplexFunctions.sqrt, Real.sqrt_eq_rpow, Complex.ofReal_cpow Real.pi_pos.le]
    norm_num
  have hq : ((√Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 Real.pi_pos).ne'
  have htwo : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hneg : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
  · simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, HasValueOffCuts, ArgumentsHaveValuesOffCuts, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, hF, hdef, htwo, hneg, ← hw, PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
      hd, hs]
  · have hu : HasDerivAt (fun v : ℂ => (env "c" + env "d" * v) * ComplexFunctions.sqrt w)
        (env "d" * ComplexFunctions.sqrt w) t := by
      simpa using (((hasDerivAt_id t).const_mul (env "d")).const_add (env "c")).mul_const
        (ComplexFunctions.sqrt w)
    have h := (((Heads.hasDerivAt_complexErfi _).comp t hu).const_mul
      (env "F" ^ env "a" * (√Real.pi : ℝ))).mul_const (2 * env "d" * ComplexFunctions.sqrt w)⁻¹
    rw [Section02_03.erfi_derivative_algebraic_identity hs hq hd, mul_pow, hs2, Complex.cpow_def_of_ne_zero hF,
      ← Complex.exp_add] at h
    convert h using 1
    · funext v
      simp [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, hval, hpi, ← hw, Complex.cpow_neg_one,
        Complex.cpow_def_of_ne_zero hF]
    · simp only [rubi02_03Rule010ExpOfQuadraticBinomialInLinearClosedForm, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, Function.update_self, undefinedAtZerosOf, undefinedOnBranchCutsOf]
      simp [Complex.cpow_def_of_ne_zero hF, hw]
      ring_nf

end

end OSR.Rubi
