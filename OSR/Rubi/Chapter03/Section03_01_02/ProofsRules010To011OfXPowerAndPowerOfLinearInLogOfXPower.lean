module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.Logarithmic

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

set_option maxHeartbeats 1200000 in
theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_holds_real_integer_exponents : rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.conditions rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.body rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.result rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ Toolkit.logarithmPowerRaisingBoundaryTerm Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne Toolkit.logarithmPowerRaisingCoefficient (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  have guard := hcs (.ne Toolkit.bTimesNTimesPPlusOne (.int 0)) (by simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent])
  have h := hF.self_of_nhds
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, hm] at h
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, hn] at h
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, hp] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have logDef : ∀ z, FieldInterpretation.real.lnDefined z ↔ 0 < z := fun _ => Iff.rfl
  have logOk : ∀ z, DerivativeLaws.real.lnOk z ↔ 0 < z := fun _ => Iff.rfl
  norm_num [Condition.Holds, Toolkit.bTimesNTimesPPlusOne, Toolkit.exponentPlusOne, Defined, eval, en, ep] at guard
  norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, hm, hn, hp, logDef] at h
  have hn0 : n ≠ 0 := by grind
  have hpos : 0 < env "c" * t^n := by grind
  have hc : env "c" ≠ 0 := left_ne_zero_of_mul hpos.ne'
  have ht : t ≠ 0 := by
    intro eq
    simp [eq, zero_zpow _ hn0] at hpos
  have hD : m < 0 → env "d" * t ≠ 0 := by grind
  have hL : p < 0 → env "a" + env "b" * FieldInterpretation.real.ln (env "c" * t^n) ≠ 0 := by grind
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne, Toolkit.logarithmPowerRaisingCoefficient, Toolkit.logarithmPowerRaisingBoundaryTerm, Toolkit.bTimesNTimesPPlusOne, Toolkit.exponentPlusOne,
    IsDifferentiable, Defined, eval, derivativeExpr, Expr.varList, hm, hn, hp, Toolkit.toInt_add_one hp, Toolkit.toInt_sub_one hn, Toolkit.toInt_sub_one hm,
    Toolkit.toInt_neg_one, logDef, logOk, hpos]
  all_goals try simp only [em, en, ep, Int.cast_ne_zero]
  all_goals try solve | grind -ring
  rw [Toolkit.zpow_succ_of_ne_zero _ p hL]
  have hlog : t * ((t^n)⁻¹ * (env "c")⁻¹ * (env "c" * ((n : ℝ) * t^(n + -1)))) = n := by
    rw [show n + -1 = n - 1 by omega, zpow_sub_one₀ ht]
    field_simp
  have hden : env "b" * n * ((p : ℝ)+1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero guard.1.1 (Int.cast_ne_zero.mpr hn0)) guard.2
  rw [mul_right_comm _ ((_+_)⁻¹ * (_⁻¹ * _⁻¹)), ← add_mul, ← mul_inv_rev (env "b") (n : ℝ), ← mul_inv_rev (env "b" * n) ((p : ℝ)+1),
    ← div_eq_mul_inv, eq_div_iff hden]
  generalize env "a" + env "b" * FieldInterpretation.real.ln (env "c" * t^n) = L
  linear_combination -(L^p * L) * Toolkit.intCast_mul_zpow_pred_mul_self _ m hD -
    (env "d" * t)^m * ((p : ℝ)+1) * L^p * env "b" * hlog

/-- On the lower side of the cut the limit differs from the principal value. -/
theorem Section03_01_02.not_continuousAt_log_neg_one : ¬ ContinuousAt Complex.log (-1) := by
  intro h
  have : (𝓝[{z : ℂ | z.im < 0}] (-1 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [Complex.closure_setOfPred_im_lt]; simp)
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
    (by norm_num) (by norm_num)
  have eq := tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds) below
  have hi := congrArg Complex.im eq
  norm_num [Complex.log_neg_one] at hi
  linarith [Real.pi_pos]

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.conditions rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.body rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.result rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.integrals
  intro h
  let env : String → ℂ := fun s => if s = "m" then -1 else if s = "a" ∨ s = "p" then 0 else 1
  have hz : FieldInterpretation.complex.toInt? (0 : ℂ) = some 0 := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)
  have ho : FieldInterpretation.complex.toInt? (1 : ℂ) = some 1 := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by simp)
  have hdef : ∀ z, FieldInterpretation.complex.lnDefined z ↔ z ≠ 0 := fun _ => Iff.rfl
  have log : FieldInterpretation.complex.ln = Complex.log := rfl
  have hh := h env (by norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Condition.Holds, Toolkit.bTimesNTimesPPlusOne, Toolkit.exponentPlusOne, Defined, eval, env]) (-1) (by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Defined, eval, env, hz, ho, Toolkit.toInt_neg_one, hdef, hw])
  let z := eval FieldInterpretation.complex (Function.update env "x" (-1)) Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne
  have hder := (hh.2 (fun _ w => z*w) (by
    intro i hi
    simp only [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, List.mem_singleton] at hi
    subst i
    simpa using (hasDerivAt_id' (-1 : ℂ)).const_mul z)).2
  apply Section03_01_02.not_continuousAt_log_neg_one
  apply hder.continuousAt.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with w hw
  norm_num [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, assignmentWithIntegralValues, Toolkit.logarithmPowerRaisingBoundaryTerm, Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne, Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Toolkit.bTimesNTimesPPlusOne, Toolkit.logarithmPowerRaisingCoefficient, Toolkit.exponentPlusOne,
    eval, env, hz, ho, Toolkit.toInt_neg_one, hw, log]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.HoldsIn I := by
  refine Toolkit.rewriting_holds_with_common_factor (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.var "q"))) (.var "m"))
    (.pow (.var "x") (.app2 .mul (.var "m") (.var "q"))) (.pow (.var "d") (.var "m"))
    (Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN (.var "x")) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.conditions (by decide) ?_
  intro env _ t h
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [Defined, eval, hm] at h
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Defined, eval, hq] at h
  have read : I.toInt? (env "m" * env "q") = some (m*q) := (I.toInt?_eq _ _).mpr (by
    rw [(I.toInt?_eq _ _).mp hm, (I.toInt?_eq _ _).mp hq]; simp)
  norm_num [Defined, eval, hm, hq] at h
  norm_num [Defined, eval, hm, hq, read, mul_zpow]
  have hn : m*q < 0 → t ≠ 0 := by
    intro hneg ht
    rcases mul_neg_iff.mp hneg with h1 | h1
    · exact h.1 h1.2 ht
    · exact (h.2 h1.1).2 (by rw [ht, zero_zpow _ h1.2.ne'])
  rw [mul_comm m q, zpow_mul]
  grind

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_real_integer_exponents : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.Holds .real := rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_complex_integer_exponents : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.Holds .complex := rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.1.2 #10: raising `p` by 1. -/
theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.conditions
      rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.body rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.result
      rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.integrals := by
  intro env hcs t hF
  simp [rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent, Toolkit.logarithmPowerRaisingCoefficient, Toolkit.logarithmPowerRaisingBoundaryTerm, Toolkit.dxPowerMTimesLogarithmTermPowerPPlusOne, Toolkit.bTimesNTimesPPlusOne,
    Toolkit.dxPowerMTimesPowerOfLogarithmTerm, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, Toolkit.exponentPlusOne, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨⟨hn1, hn2⟩, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul ((K.hasDerivAt_comp_div (f := fun v => d * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.ln (c * P.pow v n)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = P.pow (a + b * I.ln (c * P.pow t n)) p
    * (a + b * I.ln (c * P.pow t n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t n = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_holds_real : rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent.HoldsForAllExponents .real :=
  rubi03_01_02Rule010XPowerTimesPowerOfLinearInLogOfXPowerSubstitutionRaisingExponent_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.2 #11, the form with a power weight, fails at `c = d = -1`, `n = q = 1`, `m = 1/2`, `a = p
  = 1`,
`b = 0` and `x = -1`: the integrand contains `(-x) ^ (1/2)`, the new integral `x ^ (1/2)`. -/
theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_not_holds_real : ¬rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "c" ∨ s = "d" then -1 else if s = "m" then 2⁻¹ else
    if s = "b" then 0 else 1
  have hcs : ∀ c ∈ rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator]
  have hx0 : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hx1 : ∀ᶠ x in 𝓝 (-1 : ℝ), 0 < -x :=
    (isOpen_lt continuous_const continuous_neg).mem_nhds (by norm_num)
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" v) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.body := by
    filter_upwards [hx0, hx1] with x h0 h1
    have e1 : PowerExtension.real.pow x 1 = x := PowerDerivativeLaws.real.pow_one x
    have d1 := PowerDerivativeLaws.real.defined_one h0
    have d2 : PowerExtension.real.powDefined (-x) 2⁻¹ := Or.inl h1
    have d3 := PowerDerivativeLaws.real.defined_one (one_ne_zero (α := ℝ))
    have d4 : FieldInterpretation.real.lnDefined (-x) := h1
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
      Function.update, e1]
    exact ⟨⟨d1, d2⟩, ⟨d1, d4⟩, d3⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
    Function.update] at hI
  rcases hI.1 with h | ⟨-, k, hk⟩
  · linarith
  · have h2 : (2 * k : ℝ) = 1 := by rw [← hk]; norm_num
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega

/-- 3.1.2 #11, the form with a power weight, fails over `ℂ` at `c = d = -1`, `n = q = 1`, `m =
  1/2`, `a = p = 1`,
`b = 0` and `x = -1`: the integrand contains `(-x) ^ (1/2)`, the new integral `x ^ (1/2)`. -/
theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_not_holds_off_all_cuts : ¬rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.HoldsOffAllCuts .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then -1 else if s = "m" then 2⁻¹ else
    if s = "b" then 0 else 1
  have hcs : ∀ c ∈ rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c :=
    by
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator]
  have hx0 : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hx1 : ∀ᶠ x in 𝓝 (-1 : ℂ), 0 < (-x).re :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_neg)).mem_nhds (by norm_num)
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.body := by
    filter_upwards [hx0, hx1] with x h0 h1
    have e1 : PowerExtension.complex.pow x 1 = x := PowerDerivativeLaws.complex.pow_one x
    have d1 := PowerDerivativeLaws.complex.defined_one h0
    have d2 : PowerExtension.complex.powDefined (-x) 2⁻¹ := Or.inl (Or.inl h1)
    have d3 := PowerDerivativeLaws.complex.defined_one (one_ne_zero (α := ℂ))
    have d4 : FieldInterpretation.complex.lnDefined (-x) := neg_ne_zero.2 h0
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
      Function.update, e1]
    exact ⟨⟨d1, d2⟩, ⟨d1, d4⟩, d3⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
    Function.update] at hI
  rcases hI.1 with h | ⟨-, k, hk⟩
  · simp [Complex.mem_slitPlane_iff] at h; linarith
  · have h2 : (2 * k : ℂ) = 1 := by rw [← hk]; norm_num
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega

/-- At `c = d = i`, `m = 1/2`, `a = n = p = 1`, `b = 0`, and `x = -1`, the source
contains `(-i)^(1/2)`, while the split residual integral takes `x^(1/2)` on its varying cut. -/
theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator_not_holds_complex : ¬rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.HoldsForAllExponents .complex := by
  intro h
  let env : String → ℂ := fun s => if s = "c" ∨ s = "d" then Complex.I else if s = "m" then 2⁻¹ else
    if s = "b" then 0 else 1
  have hcs : ∀ c ∈ rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c :=
    by
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator]
  have hx0 : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hx1 : ∀ᶠ x in 𝓝 (-1 : ℂ), Complex.I * x ∈ Complex.slitPlane :=
    (continuous_const.mul continuous_id).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.body := by
    filter_upwards [hx0, hx1] with x h0 h1
    have e1 : PowerExtension.complex.pow x 1 = x := PowerDerivativeLaws.complex.pow_one x
    have d1 := PowerDerivativeLaws.complex.defined_one h0
    have d2 : PowerExtension.complex.powDefined (Complex.I * x) 2⁻¹ := Or.inl h1
    have d3 := PowerDerivativeLaws.complex.defined_one (one_ne_zero (α := ℂ))
    have d4 : FieldInterpretation.complex.lnDefined (Complex.I * x) := mul_ne_zero Complex.I_ne_zero h0
    simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
      Function.update, e1]
    exact ⟨⟨d1, d2⟩, ⟨d1, d4⟩, d3⟩
  have hK : rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator.ConstantsAreOffCuts .none env := by
    constants_off_cuts [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN,
      Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, env, Complex.mem_slitPlane_iff]
  have hI := ((h.reduction_at rfl env hK hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingSplitNumerator, Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN, Toolkit.aPlusBTimesLogarithmOfCTimesPowerN, DefinedWithPowers, evalWithPowers, env,
    Function.update] at hI
  rcases hI.1 with h | ⟨-, k, hk⟩
  · simp [Complex.mem_slitPlane_iff] at h; linarith
  · have h2 : (2 * k : ℂ) = 1 := by rw [← hk]; norm_num
    have h3 : 2 * k = 1 := by exact_mod_cast h2
    omega

end

end OSR.Rubi
