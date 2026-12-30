module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.Lemmas
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
public import OSR.Toolkit.LogIntegral
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Rubi section 8.3: proofs (core v2 layout, docs/core-v2.md)

Each `…_holdsF` proves a rule in any interpretation with the power laws (`PowerDerivativeLaws`) and the
integral function (`IntegralFunctionDerivativeLaws`, `ExponentialIntegralEDerivativeLaws`, or `LogarithmIntegralDerivativeLaws`); the statements over ℝ and
over ℂ are its instances. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {G : 𝕜 → 𝕜} {D : Set 𝕜}

variable {Eₙ : 𝕜 → 𝕜 → 𝕜} {Dₙ : 𝕜 → Set 𝕜}

theorem rubi08_03Rule002XPowerTimesExpIntegralEReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ec : Section08_03.ExponentialIntegralEDerivativeLaws I Eₙ Dₙ) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule002XPowerTimesExpIntegralEReduction.conditions rubi08_03Rule002XPowerTimesExpIntegralEReduction.body
      rubi08_03Rule002XPowerTimesExpIntegralEReduction.result rubi08_03Rule002XPowerTimesExpIntegralEReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule002XPowerTimesExpIntegralEReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ec.head, ec.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "b" = b at *
  obtain ⟨hp, hD⟩ := hF
  obtain ⟨hmn, hk, hm, -⟩ := hcs
  have hD1 : ∀ᶠ v in 𝓝 t, b * v ∈ Dₙ (n + 1) := hD.mono fun v => ec.add_one m n hmn hk hm _
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + -1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m (-1) hv
  have hb : b ≠ 0 := left_ne_zero_of_mul (ec.ne_zero _ _ hD.self_of_nhds)
  have hb1 : ∀ᶠ _ in 𝓝 t, ¬b = 0 ∨ P.powDefined b (-1) := .of_forall fun _ => Or.inl hb
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hE := (ec.deriv _ _ hD1.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul b)
  have H := (((K.deriv t m hp.self_of_nhds).fun_mul hE).fun_neg.mul_const b⁻¹).fun_add
    (hΦ.const_mul (m * b⁻¹))
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by
    simp only [Function.comp]; ring)
  simp only [Function.comp, sub_eq_add_neg, add_neg_cancel_right]
  field_simp
  ring

theorem rubi08_03Rule002XPowerTimesExpIntegralEReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule002XPowerTimesExpIntegralEReduction.heads rubi08_03Rule002XPowerTimesExpIntegralEReduction .real :=
  ⟨Section08_03.expIntegralE_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule002XPowerTimesExpIntegralEReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.ExponentialIntegralEDerivativeLaws.real hE)⟩

theorem rubi08_03Rule002XPowerTimesExpIntegralEReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule002XPowerTimesExpIntegralEReduction.heads rubi08_03Rule002XPowerTimesExpIntegralEReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralE_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule002XPowerTimesExpIntegralEReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.ExponentialIntegralEDerivativeLaws.complex hE)⟩

theorem rubi08_03Rule004XPowerTimesExpIntegralEReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ec : Section08_03.ExponentialIntegralEDerivativeLaws I Eₙ Dₙ) (oc : ∀ a b, I.lt a b → a ≠ b) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule004XPowerTimesExpIntegralEReduction.conditions rubi08_03Rule004XPowerTimesExpIntegralEReduction.body
      rubi08_03Rule004XPowerTimesExpIntegralEReduction.result rubi08_03Rule004XPowerTimesExpIntegralEReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule004XPowerTimesExpIntegralEReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ec.head, ec.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "n" = n, env "b" = b at *
  obtain ⟨hp, hD⟩ := hF
  have hm : m + 1 ≠ 0 := fun h => oc _ _ hcs.2.2.1 (eq_neg_of_add_eq_zero_left h)
  have hD1 : ∀ᶠ v in 𝓝 t, b * v ∈ Dₙ (n + -1) := hD.mono fun v => ec.sub_one n _
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hE := (ec.deriv _ _ hD.self_of_nhds).comp t ((hasDerivAt_id' t).const_mul b)
  have H := (((K.deriv t (m + 1) hp1.self_of_nhds).fun_mul hE).mul_const (m + 1)⁻¹).fun_add
    (hΦ.const_mul (b * (m + 1)⁻¹))
  refine H.congr_deriv ?_
  simp only [Function.comp, add_sub_cancel_right]
  field_simp
  ring

theorem rubi08_03Rule004XPowerTimesExpIntegralEReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule004XPowerTimesExpIntegralEReduction.heads rubi08_03Rule004XPowerTimesExpIntegralEReduction .real :=
  ⟨Section08_03.expIntegralE_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule004XPowerTimesExpIntegralEReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.ExponentialIntegralEDerivativeLaws.real hE)
    StrictOrderLaws.real.ne⟩

theorem rubi08_03Rule004XPowerTimesExpIntegralEReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule004XPowerTimesExpIntegralEReduction.heads rubi08_03Rule004XPowerTimesExpIntegralEReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralE_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule004XPowerTimesExpIntegralEReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.ExponentialIntegralEDerivativeLaws.complex hE)
    StrictOrderLaws.complex.ne⟩

theorem rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated.heads rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated.heads, Heads.expIntegralE], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated.heads rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule009LinearPowerTimesExpIntegralEUnevaluated.heads, Heads.expIntegralE], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated.heads rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated.heads, Heads.expIntegralEi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated.heads rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule012ExpIntegralEiOverLinearUnevaluated.heads, Heads.expIntegralEi], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩


theorem rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction_holds_of_laws (K : PowerDerivativeLaws I P) (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D)
    (h1 : ∀ m, I.lt 0 m → m + 1 ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction.conditions rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction.body
      rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction.result rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_two, K.pow_neg_one] at hcs hF ⊢
  generalize env "m" = m, env "b" = b at *
  have hm := h1 m hcs.2.1
  obtain ⟨hp, hD⟩ := hF
  have hp1 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + 1) := hp.mono fun v hv => by
    simpa using K.shift_defined v m 1 hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  exact ic.hasDerivAt_power_mul_sq_by_parts K hp.self_of_nhds hD.self_of_nhds hm hΦ

theorem rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction.heads rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE)
    (fun _ => add_one_ne_zero_of_pos_real)⟩

theorem rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction.heads rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule015XPowerTimesExpIntegralEiSquaredReduction_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE)
    (fun _ => add_one_ne_zero_of_pos_complex)⟩

theorem rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction_holds_of_laws (K : PowerDerivativeLaws I P)
    (ic : IntegralFunctionDerivativeLaws I ⟨"rubi1", "ExpIntegralEi"⟩ G I.exp D) (Lc : LogDerivativeLaws I)
    (h0 : ∀ u ∈ D, u ≠ 0)
    (he : ∀ w q, I.lnDefined w → P.powDefined w q ∧ ∀ s, I.exp (s + q * I.ln w) = I.exp s * P.pow w q) :
    ReductionHoldsForAllExponents I P "x" rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction.conditions rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction.body
      rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction.result rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues, ic.head, ic.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨⟨hp, hl⟩, hD⟩ := hF
  have hx := K.ne_zero _ _ hp.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 t, ¬a + b * I.ln (c * P.pow v n) = 0 ∨
      P.powDefined (a + b * I.ln (c * P.pow v n)) (-1) := hD.mono fun v hv =>
    Or.inl (right_ne_zero_of_mul (h0 _ hv))
  have hq : ∀ᶠ v in 𝓝 t, P.powDefined (c * P.pow v n) (b * d) := hl.mono fun v hv => (he _ _ hv).1
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have hu := h0 _ hD.self_of_nhds
  have hG := ic.hasDerivAt_comp_linear_ln_monomial K Lc hp.self_of_nhds hl.self_of_nhds hD.self_of_nhds hu
  have H := ((hasDerivAt_id' t).fun_mul hG).fun_add
    (hΦ.const_mul (b * n * I.exp (a * d))).fun_neg
  refine (H.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => by beta_reduce; ring)
  have hd := left_ne_zero_of_mul hu
  have hr := right_ne_zero_of_mul hu
  have e1 := (he _ (b * d) hl.self_of_nhds).2 (a * d)
  rw [show a * d + b * d * I.ln (c * P.pow t n) = d * (a + b * I.ln (c * P.pow t n)) by ring] at e1
  rw [e1]
  field_simp
  ring

theorem rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction.heads rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction .real :=
  ⟨Section08_03.expIntegralEi_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real hE) (LogDerivativeLaws.real_with_heads E) (fun _ h => h)
    fun w q hw => ⟨Or.inl hw, fun s => by
      change Real.exp (s + q * Real.log w) = Real.exp s * w ^ q
      rw [Real.exp_add, Real.rpow_def_of_pos hw, mul_comm q]⟩⟩

theorem rubi08_03Rule025LogIntegralOverXClosedForm_holds_of_laws (K : PowerDerivativeLaws I P) (lc : LogarithmIntegralDerivativeLaws I G D) :
    AntiderivativeHoldsForAllExponents I P "x" rubi08_03Rule025LogIntegralOverXClosedForm.conditions rubi08_03Rule025LogIntegralOverXClosedForm.body rubi08_03Rule025LogIntegralOverXClosedForm.result := by
  intro env hcs t hF
  simp [rubi08_03Rule025LogIntegralOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, lc.head, lc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "b" = b at *
  obtain ⟨hD, hx⟩ := hF
  have hl : ∀ᶠ v in 𝓝 t, I.lnDefined (b * v) := hD.mono fun v hv => (lc.ln _ hv).1
  obtain ⟨-, h0, h1, hz⟩ := lc.ln _ hD.self_of_nhds
  have ht : t ≠ 0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hx.self_of_nhds
  refine ⟨by tauto, ?_⟩
  have hu := (hasDerivAt_id' t).const_mul b
  have H := hu.fun_neg.fun_add ((h1.comp t hu).fun_mul ((lc.deriv _ hD.self_of_nhds).comp t hu))
  refine H.congr_deriv ?_
  simp only [Function.comp]
  have hb : b ≠ 0 := left_ne_zero_of_mul hz
  field_simp
  ring

theorem rubi08_03Rule025LogIntegralOverXClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule025LogIntegralOverXClosedForm.heads rubi08_03Rule025LogIntegralOverXClosedForm .real :=
  ⟨logIntegral_allHeadsHaveMeaning_real, fun E hE => rubi08_03Rule025LogIntegralOverXClosedForm_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (LogarithmIntegralDerivativeLaws.real hE)⟩

theorem rubi08_03Rule025LogIntegralOverXClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule025LogIntegralOverXClosedForm.heads rubi08_03Rule025LogIntegralOverXClosedForm .complex := .of_off_all_cuts (by decide) <|
  ⟨logIntegral_allHeadsHaveMeaning_complex, fun E hE => rubi08_03Rule025LogIntegralOverXClosedForm_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (LogarithmIntegralDerivativeLaws.complex hE)⟩

theorem rubi08_03Rule026LogIntegralOverLinearUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule026LogIntegralOverLinearUnevaluated.heads rubi08_03Rule026LogIntegralOverLinearUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule026LogIntegralOverLinearUnevaluated.heads, Heads.logIntegral], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi08_03Rule026LogIntegralOverLinearUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule026LogIntegralOverLinearUnevaluated.heads rubi08_03Rule026LogIntegralOverLinearUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule026LogIntegralOverLinearUnevaluated.heads, Heads.logIntegral], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩


end

/-! ### Off the branch cuts -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction` over ℂ, off the branch cuts. -/
theorem rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction.heads rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) Section08_03.expIntegralEi_allHeadsHaveMeaning_complex
    (fun E _ => branchCutsAreThin_mul_pow (by decide) (by decide) (by simp [rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction]) (by simp [rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction])
      (by decide) (by decide))
    fun E hE => let H := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_complex hE
      rubi08_03Rule021ExpIntegralEiOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E).pow ⟨H.head, H.dom, H.deriv⟩ (LogDerivativeLaws.complex_away_from_log_cut E) (fun _ h => Complex.slitPlane_ne_zero h)
        fun w q hw => ⟨.inl hw, fun s => by
          change Complex.exp (s + q * Complex.log w) = Complex.exp s * w ^ q
          rw [Complex.exp_add, Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hw), mul_comm q]⟩

end

section OrderZeroRefutations

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def zeroOrderSample {𝕜 : Type} [Field 𝕜] (v : String) : 𝕜 :=
  if v = "n" then 0 else if v = "a" then -1 / 2 else if v = "c" then 2 else 1

private theorem real_near_zero : ∀ᶠ v in 𝓝 (0 : ℝ), -(1 / 4) < v ∧ v < 1 / 4 :=
  Ioo_mem_nhds (by norm_num) (by norm_num)

private theorem complex_near_zero : ∀ᶠ v in 𝓝 (0 : ℂ), -(1 / 4) < v.re ∧ v.re < 1 / 4 :=
  Complex.continuous_re.continuousAt (Ioo_mem_nhds (by norm_num) (by norm_num))

private theorem zero_source_real {v : ℝ} (_hl : -(1 / 4) < v) (hu : v < 1 / 4) :
    (-(1 / 2) + v) ∈ Heads.realExpIntegralEDomain 0 := by
  refine Or.inr ⟨?_, ⟨0, by norm_num⟩⟩
  intro e
  have he := congrArg id e
  norm_num at he
  linarith

/-- At order zero the source is regular at `a + b*x = -1/2`, but the written neighboring order is not. -/
theorem rubi08_03Rule001ExpIntegralEClosedForm_not_holds_real :
    ¬ rubi08_03Rule001ExpIntegralEClosedForm.HoldsForAllExponentsWithHeads rubi08_03Rule001ExpIntegralEClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have headLaw := Section08_03.ExponentialIntegralEDerivativeLaws.real (show E.Admits _ [Heads.expIntegralE] from hE)
  have hdom (n z : ℝ) := headLaw.dom n z
  change ∀ n z, E.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ Heads.realExpIntegralEDomain n at hdom
  have hD := (h.2 E hE)
  change rubi08_03Rule001ExpIntegralEClosedForm.HoldsOnDomain _ _ _ _ rubi08_03Rule001ExpIntegralEClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_03Rule001ExpIntegralEClosedForm) rfl
    zeroOrderSample (0 : ℝ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi08_03Rule001ExpIntegralEClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    norm_num [rubi08_03Rule001ExpIntegralEClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff,
        show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by norm_num⟩]
  · filter_upwards [real_near_zero] with v hv
    have hs := zero_source_real hv.1 hv.2
    norm_num [rubi08_03Rule001ExpIntegralEClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hdom, hs]
  · norm_num [rubi08_03Rule001ExpIntegralEClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hdom, Heads.realExpIntegralEDomain, Set.mem_ofPred_eq]
    intro k hk
    have h := congrArg id hk
    norm_num at h
    have := Nat.cast_nonneg (α := ℝ) k
    linarith

/-- At order zero the source is regular at `a + b*x = -1/2`, but the written neighboring order is not. -/
theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReduction_not_holds_real :
    ¬ rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.HoldsForAllExponentsWithHeads rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have headLaw := Section08_03.ExponentialIntegralEDerivativeLaws.real (show E.Admits _ [Heads.expIntegralE] from hE)
  have hdom (n z : ℝ) := headLaw.dom n z
  change ∀ n z, E.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ Heads.realExpIntegralEDomain n at hdom
  have hD := (h.2 E hE)
  change rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.HoldsOnDomain _ _ _ _ rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi08_03Rule007LinearPowerTimesExpIntegralEReduction) rfl
    zeroOrderSample (0 : ℝ) ?_ ?_ (rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.integrals[0]) List.mem_cons_self ?_ hD
  · intro c hc
    simp only [rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff,
        show ∃ k : ℤ, (1 : ℝ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (0 : ℝ) = k from ⟨0, by norm_num⟩]
  · filter_upwards [real_near_zero] with v hv
    have hs := zero_source_real hv.1 hv.2
    have hw : 0 < (2 + v : ℝ) := by linarith
    norm_num [rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hdom, hs, hw]
  · norm_num [rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hdom, Heads.realExpIntegralEDomain, Set.mem_ofPred_eq]
    intro k hk
    have h := congrArg id hk
    norm_num at h
    have := Nat.cast_nonneg (α := ℝ) k
    linarith

private theorem zero_source_complex {v : ℂ} (_hl : -(1 / 4) < v.re) (hu : v.re < 1 / 4) :
    (-(1 / 2) + v) ∈ Heads.expIntegralEDomain 0 := by
  refine Or.inr ⟨?_, ⟨0, by norm_num⟩⟩
  intro e
  have he := congrArg Complex.re e
  norm_num at he
  linarith

/-- At order zero the source is regular at `a + b*x = -1/2`, but the written neighboring order is not. -/
theorem rubi08_03Rule001ExpIntegralEClosedForm_not_holds_complex :
    ¬ rubi08_03Rule001ExpIntegralEClosedForm.HoldsForAllExponentsWithHeads rubi08_03Rule001ExpIntegralEClosedForm.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have headLaw := Section08_03.ExponentialIntegralEDerivativeLaws.complex (show E.Admits _ [Heads.expIntegralE] from hE)
  have hdom (n z : ℂ) := headLaw.dom n z
  change ∀ n z, E.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ Heads.expIntegralEDomain n at hdom
  have hD := (h.2 E hE).2.2
  change rubi08_03Rule001ExpIntegralEClosedForm.HoldsOnDomain _ _ _ _ rubi08_03Rule001ExpIntegralEClosedForm.body at hD
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_03Rule001ExpIntegralEClosedForm) rfl
    zeroOrderSample (0 : ℂ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi08_03Rule001ExpIntegralEClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst c
    norm_num [rubi08_03Rule001ExpIntegralEClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff,
        show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (0 : ℂ) = k from ⟨0, by norm_num⟩]
  · filter_upwards [complex_near_zero] with v hv
    have hs := zero_source_complex hv.1 hv.2
    norm_num [rubi08_03Rule001ExpIntegralEClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hdom, hs]
  · norm_num [rubi08_03Rule001ExpIntegralEClosedForm, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hdom, Heads.expIntegralEDomain, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff]
    intro k hk
    have h := congrArg Complex.re hk
    norm_num at h
    have := Nat.cast_nonneg (α := ℝ) k
    linarith

/-- At order zero the source is regular at `a + b*x = -1/2`, but the written neighboring order is not. -/
theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReduction_not_holds_complex :
    ¬ rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.HoldsForAllExponentsWithHeads rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have headLaw := Section08_03.ExponentialIntegralEDerivativeLaws.complex (show E.Admits _ [Heads.expIntegralE] from hE)
  have hdom (n z : ℂ) := headLaw.dom n z
  change ∀ n z, E.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [n, z] ↔ z ∈ Heads.expIntegralEDomain n at hdom
  have hD := (h.2 E hE).2.2
  change rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.HoldsOnDomain _ _ _ _ rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.body at hD
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi08_03Rule007LinearPowerTimesExpIntegralEReduction) rfl
    zeroOrderSample (0 : ℂ) ?_ ?_ (rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.integrals[0]) List.mem_cons_self ?_ hD
  · intro c hc
    simp only [rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue?_eq_some_iff,
        show ∃ k : ℤ, (1 : ℂ) = k from ⟨1, by norm_num⟩,
        show ∃ k : ℤ, (0 : ℂ) = k from ⟨0, by norm_num⟩]
  · filter_upwards [complex_near_zero] with v hv
    have hs := zero_source_complex hv.1 hv.2
    have hw : 0 < 2 + v.re := by linarith
    norm_num [rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hdom, hs, hw]
  · norm_num [rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, zeroOrderSample, Function.update, evalWithPowers, evalArgumentsWithPowers, HasValueOffCuts, ArgumentsHaveValuesOffCuts, ConditionHoldsWithPrincipalValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.varList, Expr.variesWith, PrincipalDomain.complex, Complex.mem_slitPlane_iff, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hdom, Heads.expIntegralEDomain, Set.mem_ofPred_eq, Complex.mem_slitPlane_iff]
    intro k hk
    have h := congrArg Complex.re hk
    norm_num at h
    have := Nat.cast_nonneg (α := ℝ) k
    linarith

end OrderZeroRefutations

end OSR.Rubi
