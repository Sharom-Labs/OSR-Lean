module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Toolkit.NonzeroFactors
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# RUBI 5.3.7 #47 and #49 over ℝ and, off the branch cuts of their arctangents, over ℂ

`arctan (tanh z)` has the derivative `1 / (cosh² z + sinh² z) = sech (2 z)`, and `arctan (coth z)`
has
`- sech (2 z)`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem Section05_03_07.cosh_two_mul (F : TrigAndExpLaws I) (z : 𝕜) :
    I.fn .cosh (2 * z) = I.fn .cosh z ^ 2 + I.fn .sinh z ^ 2 := by
  have h := F.exp_ne z
  rw [F.cosh_exp, F.cosh_exp, F.sinh_exp, two_mul, F.exp_add]
  generalize I.exp z = w at h
  field_simp
  ring

theorem Section05_03_07.hasDerivAt_const_add_const_mul (a b t : 𝕜) : HasDerivAt (fun v => a + b * v) b t :=
  (((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b)

theorem Section05_03_07.hasDerivAt_tanh (F : TrigAndExpLaws I) {z : 𝕜} (h : I.fn .cosh z ≠ 0) :
    HasDerivAt (I.fn .tanh) ((I.fn .cosh z ^ 2)⁻¹) z := by
  rw [show I.fn .tanh = fun w => I.fn .sinh w * (I.fn .cosh w)⁻¹ from funext F.tanh_eq]
  refine ((F.sinh z).fun_mul ((F.cosh z).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination F.hsq z

/-- `arctan (tanh z)` where it is defined. -/
theorem Section05_03_07.hasDerivAt_arctan_tanh_of_linear (F : TrigAndExpLaws I) (A : ArctanDerivativeLaws I) {a b t : 𝕜}
    (h : I.fnDefined .tanh (a + b * t)) (h1 : I.arctanDefined (I.fn .tanh (a + b * t))) :
    I.fn .cosh (2 * a + 2 * b * t) ≠ 0 ∧
      HasDerivAt (fun v => I.arctan (I.fn .tanh (a + b * v)))
        ((b * I.fn .sech (2 * a + 2 * b * t))) t := by
  have h0 := F.tanh_ne _ h
  have h2 := A.ne _ h1
  rw [F.sech_eq, show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, cosh_two_mul F]
  have h3 := hasDerivAt_fun_comp (f := fun v => I.fn .tanh (a + b * v)) (A.arctan _ h1)
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (hasDerivAt_tanh F h0) (hasDerivAt_const_add_const_mul a b t))
  rw [F.tanh_eq] at h2 h3
  generalize I.fn .cosh (a + b * t) = C at *
  generalize I.fn .sinh (a + b * t) = S at *
  have h4 : C ^ 2 + S ^ 2 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
  refine ⟨h4, h3.congr_deriv ?_⟩
  have h5 : S ^ 2 + C ^ 2 ≠ 0 := by rwa [add_comm]
  field_simp
  try ring

theorem Section05_03_07.hasDerivAt_coth (F : TrigAndExpLaws I) {z : 𝕜} (h : I.fn .sinh z ≠ 0) :
    HasDerivAt (I.fn .coth) (-(I.fn .sinh z ^ 2)⁻¹) z := by
  rw [show I.fn .coth = fun w => I.fn .cosh w * (I.fn .sinh w)⁻¹ from funext F.coth_eq]
  refine ((F.cosh z).fun_mul ((F.sinh z).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination -F.hsq z

/-- `arctan (coth z)` where it is defined. -/
theorem Section05_03_07.hasDerivAt_arctan_coth_of_linear (F : TrigAndExpLaws I) (A : ArctanDerivativeLaws I) {a b t : 𝕜}
    (h : I.fnDefined .coth (a + b * t)) (h1 : I.arctanDefined (I.fn .coth (a + b * t))) :
    I.fn .cosh (2 * a + 2 * b * t) ≠ 0 ∧
      HasDerivAt (fun v => I.arctan (I.fn .coth (a + b * v)))
        (-(b * I.fn .sech (2 * a + 2 * b * t))) t := by
  have h0 := F.coth_ne _ h
  have h2 := A.ne _ h1
  rw [F.sech_eq, show 2 * a + 2 * b * t = 2 * (a + b * t) by ring, cosh_two_mul F]
  have h3 := hasDerivAt_fun_comp (f := fun v => I.fn .coth (a + b * v)) (A.arctan _ h1)
    (hasDerivAt_fun_comp (f := fun v => a + b * v) (hasDerivAt_coth F h0) (hasDerivAt_const_add_const_mul a b t))
  rw [F.coth_eq] at h2 h3
  generalize I.fn .cosh (a + b * t) = C at *
  generalize I.fn .sinh (a + b * t) = S at *
  have h4 : C ^ 2 + S ^ 2 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
  refine ⟨h4, h3.congr_deriv ?_⟩
  have h5 : S ^ 2 + C ^ 2 ≠ 0 := by rwa [add_comm]
  field_simp
  try ring

theorem rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (F : TrigAndExpLaws I)
    (A : ArctanDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.conditions rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.body
        rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.result rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, hm, hf, hb⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have hm1 : m + 1 ≠ 0 := N.above _ hm
  have g1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have g2 : ∀ᶠ v in 𝓝 t, I.fnDefined .sech (2 * a + 2 * b * v) :=
    (h2.and h3).mono fun v h => F.sech_of _ (Section05_03_07.hasDerivAt_arctan_tanh_of_linear F A h.1 h.2).1
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp only [hf, hm1]; tauto, ?_⟩⟩
  have hp := hasDerivAt_fun_comp (f := fun v => e + f * v) (K.deriv _ _ g1.self_of_nhds) (Section05_03_07.hasDerivAt_const_add_const_mul e f t)
  have ha := (Section05_03_07.hasDerivAt_arctan_tanh_of_linear F A h2.self_of_nhds h3.self_of_nhds).2
  refine (((hp.fun_mul ha).mul_const _).fun_add (hΦ.const_mul _).fun_neg).congr_deriv ?_
  rw [add_sub_cancel_right]
  generalize P.pow (e + f * t) (m + 1) = U
  generalize P.pow (e + f * t) m = V
  generalize I.arctan (I.fn .tanh (a + b * t)) = W
  generalize I.fn .sech (2 * a + 2 * b * t) = Z
  field_simp
  try ring

theorem rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy_holds_real : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.heads rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.heads], fun E _ => rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy_holds_of_laws _ _
      (PowerDerivativeLaws.realWithHeads E)
    (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (OrderImpliesNonzeroLaws.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads
    rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.heads rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy.heads]) (fun E _ =>
    branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have F := TrigAndExpLaws.complexWithHeads E
      have K := PowerDerivativeLaws.complexWithHeads E
      have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy])
      simp [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy, DefinedWithPowers, evalWithPowers] at hF
      have h2 := hF.2.1
      have hd := h2.mono fun v h =>
        hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Section05_03_07.hasDerivAt_tanh F (F.tanh_ne _ h))
          (Section05_03_07.hasDerivAt_const_add_const_mul (env "a") (env "b") v)
      refine ⟨h2.mono fun v h => ?_, (HasNonzeroDerivativeNear.one_add_sq (hd.mono fun v h => h.differentiableAt)
        fun hc => ?_).congr fun v => ?_⟩
      · simpa [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy, DefinedWithPowers, evalWithPowers] using h
      · have h3 := hd.self_of_nhds.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hc)
        have h4 := F.tanh_ne _ h2.self_of_nhds
        simp [hb, h4] at h3
      · simp [rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy, evalWithPowers, K.pow_two])
    fun E _ => rubi05_03_07Rule049LinearPowerTimesArctanOfTanhReductionListCopy_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (TrigAndExpLaws.complex_away_from_log_cut E)
        (ArctanDerivativeLaws.complex_away_from_log_cut E)
      (.complex_away_from_log_cut E)

theorem rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) (F : TrigAndExpLaws I)
    (A : ArctanDerivativeLaws I) (N : OrderImpliesNonzeroLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.conditions rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.body rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.result rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨-, hm, hf, hb⟩ := hcs
  obtain ⟨h1, h2, h3⟩ := hF
  have hm1 : m + 1 ≠ 0 := N.above _ hm
  have g1 : ∀ᶠ v in 𝓝 t, P.powDefined (e + f * v) (m + 1) :=
    h1.mono fun v h => by simpa using K.shift_defined _ _ 1 h
  have g2 : ∀ᶠ v in 𝓝 t, I.fnDefined .sech (2 * a + 2 * b * v) :=
    (h2.and h3).mono fun v h => F.sech_of _ (Section05_03_07.hasDerivAt_arctan_coth_of_linear F A h.1 h.2).1
  refine ⟨by tauto, fun Φ hΦ => ⟨by simp only [hf, hm1]; tauto, ?_⟩⟩
  have hp := hasDerivAt_fun_comp (f := fun v => e + f * v) (K.deriv _ _ g1.self_of_nhds) (Section05_03_07.hasDerivAt_const_add_const_mul e f t)
  have ha := (Section05_03_07.hasDerivAt_arctan_coth_of_linear F A h2.self_of_nhds h3.self_of_nhds).2
  refine (((hp.fun_mul ha).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  rw [add_sub_cancel_right]
  generalize P.pow (e + f * t) (m + 1) = U
  generalize P.pow (e + f * t) m = V
  generalize I.arctan (I.fn .coth (a + b * t)) = W
  generalize I.fn .sech (2 * a + 2 * b * t) = Z
  field_simp
  try ring

theorem rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.heads rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.heads], fun E _ => rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction_holds_of_laws _ _ (PowerDerivativeLaws.realWithHeads E)
    (TrigAndExpLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E) (OrderImpliesNonzeroLaws.realWithHeads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.heads rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction.heads]) (fun E _ =>
    branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => by
      obtain rfl := List.mem_singleton.1 he
      have F := TrigAndExpLaws.complexWithHeads E
      have K := PowerDerivativeLaws.complexWithHeads E
      have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction])
      simp [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction, DefinedWithPowers, evalWithPowers] at hF
      have h2 := hF.2.1
      have hd := h2.mono fun v h =>
        hasDerivAt_fun_comp (f := fun v => env "a" + env "b" * v) (Section05_03_07.hasDerivAt_coth F (F.coth_ne _ h))
          (Section05_03_07.hasDerivAt_const_add_const_mul (env "a") (env "b") v)
      refine ⟨h2.mono fun v h => ?_, (HasNonzeroDerivativeNear.one_add_sq (hd.mono fun v h => h.differentiableAt)
        fun hc => ?_).congr fun v => ?_⟩
      · simpa [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction, DefinedWithPowers, evalWithPowers] using h
      · have h3 := hd.self_of_nhds.unique ((hasDerivAt_const t _).congr_of_eventuallyEq hc)
        have h4 := F.coth_ne _ h2.self_of_nhds
        simp [hb, h4] at h3
      · simp [rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction, evalWithPowers, K.pow_two])
    fun E _ => rubi05_03_07Rule051LinearPowerTimesArctanOfCothReduction_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (TrigAndExpLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)
      (.complex_away_from_log_cut E)

end OSR.Rubi
