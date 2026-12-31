module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_06.StatedRules002To006
public import OSR.Toolkit.ResultOnlyCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_06.ProofsRules002To006OfXAndIncompleteGammaInClosedForm
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem half_not_integer (k : ℤ) : (1 / 2 : ℝ) ≠ (k : ℝ) := by
  intro h
  have hk : (2 : ℝ) * k = 1 := by linarith
  have : (2 : ℤ) * k = 1 := by exact_mod_cast hk
  omega

private def logAbsSample002 : String → ℝ := fun _ => -1

private theorem logAbsSample002_source (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi08_06Rule002IncompleteGammaOverXClosedForm.heads) :
    (CoverageReading.real E).SourceAt rubi08_06Rule002IncompleteGammaOverXClosedForm logAbsSample002 (-1) := by
  have hh := hE Heads.incompleteGamma (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma] at hh
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, rubi08_06Rule002IncompleteGammaOverXClosedForm, logAbsSample002, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, half_not_integer]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    have he : E.headDefined ⟨"rubi1", "Gamma"⟩ [0, -u] := (hh [0, -u]).2.2 (Or.inl (by linarith))
    real_defined [CoverageReading.real, rubi08_06Rule002IncompleteGammaOverXClosedForm, logAbsSample002, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, he, hu, hu.ne,
      show 0 < -u by linarith]

/-- At `b=x=-1`, the source argument is positive but the result calls `log(-1)`. -/
theorem rubi08_06Rule002IncompleteGammaOverXClosedForm_not_holds_real :
    ¬ rubi08_06Rule002IncompleteGammaOverXClosedForm.HoldsForAllExponentsWithHeads rubi08_06Rule002IncompleteGammaOverXClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hs := logAbsSample002_source E hE
  have hold := h.2 E hE
  change rubi08_06Rule002IncompleteGammaOverXClosedForm.HoldsOnDomain _ _ _ _ rubi08_06Rule002IncompleteGammaOverXClosedForm.body at hold
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_06Rule002IncompleteGammaOverXClosedForm) rfl logAbsSample002 (-1) hs.1 hs.2 ?_ hold
  · real_defined [CoverageReading.real, rubi08_06Rule002IncompleteGammaOverXClosedForm, logAbsSample002, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]

/-- Use the real logarithm of `|x|`, leaving the source and other result terms intact. -/
def rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs : CalculusRule :=
  { rubi08_06Rule002IncompleteGammaOverXClosedForm with
    id := "integration.rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs"
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "gamma"⟩ (.args []))) (.app1 .ln (.app1 .abs (.var "x"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) }

noncomputable def rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs.heads : List HeadSemantics := rubi08_06Rule002IncompleteGammaOverXClosedForm.heads

private def logAbsSample006 : String → ℝ := fun s => if s = "n" then 1/2 else -1

private theorem logAbsSample006_source (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi08_06Rule006IncompleteGammaOverXClosedForm.heads) :
    (CoverageReading.real E).SourceAt rubi08_06Rule006IncompleteGammaOverXClosedForm logAbsSample006 (-1) := by
  have hh := hE Heads.incompleteGamma (.tail _ (.head _)) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma] at hh
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, rubi08_06Rule006IncompleteGammaOverXClosedForm, logAbsSample006, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, half_not_integer]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    have he : E.headDefined ⟨"rubi1", "Gamma"⟩ [(1/2), -u] := (hh [(1/2), -u]).2.2 (Or.inl (by linarith))
    real_defined [CoverageReading.real, rubi08_06Rule006IncompleteGammaOverXClosedForm, logAbsSample006, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, he, hu, hu.ne,
      show 0 < -u by linarith]

/-- At `n=1/2` and `b=x=-1`, the source argument is positive but the result calls `log(-1)`. -/
theorem rubi08_06Rule006IncompleteGammaOverXClosedForm_not_holds_real :
    ¬ rubi08_06Rule006IncompleteGammaOverXClosedForm.HoldsForAllExponentsWithHeads rubi08_06Rule006IncompleteGammaOverXClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hs := logAbsSample006_source E hE
  have hold := h.2 E hE
  change rubi08_06Rule006IncompleteGammaOverXClosedForm.HoldsOnDomain _ _ _ _ rubi08_06Rule006IncompleteGammaOverXClosedForm.body at hold
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_06Rule006IncompleteGammaOverXClosedForm) rfl logAbsSample006 (-1) hs.1 hs.2 ?_ hold
  · real_defined [CoverageReading.real, rubi08_06Rule006IncompleteGammaOverXClosedForm, logAbsSample006, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]

/-- Use the real logarithm of `|x|`, leaving the source and other result terms intact. -/
def rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs : CalculusRule :=
  { rubi08_06Rule006IncompleteGammaOverXClosedForm with
    id := "integration.rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs"
    result := (.app2 .add (.app2 .mul (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.var "n")])) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "b") (.var "x")) (.var "n"))) (.pow (.pow (.var "n") (.int 2)) (.int (-1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.var "n"), (.var "n"), (.app2 .add (.int 1) (.var "n")), (.app2 .add (.int 1) (.var "n")), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))])))) }

noncomputable def rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs.heads : List HeadSemantics := rubi08_06Rule006IncompleteGammaOverXClosedForm.heads

/-- Reflection across zero supplies the missing real half-line. -/
theorem rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs_holds_real :
    rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs.HoldsForAllExponentsWithHeads rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs.heads .real := by
  refine ⟨rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate_holds_real.1, fun E hE env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hnegOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hpneg (u : ℝ) : (PowerExtension.realWithHeads E).powDefined u (-1) ↔ u ≠ 0 := by
    refine ⟨fun h => K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr h), fun h => ?_⟩
    exact Or.inr ⟨h, -1, by norm_num⟩
  have hh := hE Heads.incompleteGamma (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma] at hh
  have hprod : ∀ᶠ x : ℝ in 𝓝 t, 0 < env "b" * x := hF.mono fun x hx => by
    simp [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule002IncompleteGammaOverXClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.args, evalArgumentsWithPowers,
      evalWithPowers, Function.update, K.pow_neg_one] at hx
    have he := hx.1
    exact (mem_realIncompleteGammaDomain_iff_pos (fun k => by positivity)).1 ((hh [0, env "b" * x]).2.1 he)
  have cond (η : String → ℝ) (ηhc : ∀ c ∈ rubi08_06Rule002IncompleteGammaOverXClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c)
      (hpos : 0 < η "b") : ∀ c ∈ rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
    simp [rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, rubi08_06Rule002IncompleteGammaOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at ηhc ⊢
    tauto
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hprod.self_of_nhds)) with hb | hb
  · let ρ := Function.update env "b" (-env "b")
    let η := ρ
    have hpos : ∀ᶠ x in 𝓝 t, x < 0 := hprod.mono fun x hx => neg_of_mul_pos_right hx hb.le
    have ρc : ∀ c ∈ rubi08_06Rule002IncompleteGammaOverXClosedForm.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
      simpa [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule002IncompleteGammaOverXClosedForm, η, ρ, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hc
    have href : Filter.Tendsto (fun x : ℝ => -x) (𝓝 (-t)) (𝓝 t) := by
      simpa using (continuous_neg.continuousAt (x := -t)).tendsto
    have hsource : ∀ᶠ x in 𝓝 (-t), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update η "x" x) rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate.body := by
      have H := href.eventually hF
      simpa [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule002IncompleteGammaOverXClosedForm, rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul] using H
    have h := rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate_holds_real.2 E hE η (cond η ρc (by simpa [η, ρ])) (-t) hsource
    have hdomain := (show Filter.Tendsto (fun x : ℝ => -x) (𝓝 t) (𝓝 (-t)) from continuous_neg.continuousAt.tendsto).eventually h.1
    refine ⟨?_, ?_⟩
    · filter_upwards [hdomain, hpos] with x hx hneg
      simpa [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule002IncompleteGammaOverXClosedForm, rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        Function.update, mul_neg, neg_mul, abs_of_neg hneg] using hx
    · have hderiv := h.2.comp t (hasDerivAt_id' t).neg
      refine (hderiv.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule002IncompleteGammaOverXClosedForm, rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
          evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul, Function.comp_def]
      · filter_upwards [hpos] with x hx
        simp [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule002IncompleteGammaOverXClosedForm, rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, evalArgumentsWithPowers,
          Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update,
          mul_neg, neg_mul, abs_of_neg hx, Function.comp_def]
  · have hpos : ∀ᶠ x in 𝓝 t, 0 < x := hprod.mono fun x hx => pos_of_mul_pos_right hx hb.le
    have h := rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate_holds_real.2 E hE env (cond env hc hb) t hF
    refine ⟨?_, h.2.congr_of_eventuallyEq ?_⟩
    · filter_upwards [h.1, hpos] with x hx hp
      simpa [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule002IncompleteGammaOverXClosedForm, rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hp] using hx
    · filter_upwards [hpos] with x hx
      simp [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule002IncompleteGammaOverXClosedForm, rubi08_06Rule002IncompleteGammaOverXClosedFormNondegenerate, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hx]

/-- Reflection across zero supplies the missing real half-line. -/
theorem rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs_holds_real :
    rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs.HoldsForAllExponentsWithHeads rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs.heads .real := by
  refine ⟨rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate_holds_real.1, fun E hE env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hnegOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hpneg (u : ℝ) : (PowerExtension.realWithHeads E).powDefined u (-1) ↔ u ≠ 0 := by
    refine ⟨fun h => K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr h), fun h => ?_⟩
    exact Or.inr ⟨h, -1, by norm_num⟩
  have hh := hE Heads.incompleteGamma (.tail _ (.head _)) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.incompleteGamma] at hh
  have hn : ¬ ∃ k, intValue? (env "n") = some k := by
    simp [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, evalWithPowers] at hc
    exact fun ⟨k, hk⟩ => hc.1 k hk
  have hn : ∀ k : ℕ, env "n" ≠ k + 1 := by
    intro k he
    exact hn ⟨(k : ℤ) + 1, (intValue?_eq_some_iff _ _).2 (by push_cast; exact he)⟩
  have hprod : ∀ᶠ x : ℝ in 𝓝 t, 0 < env "b" * x := hF.mono fun x hx => by
    simp [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.args, evalArgumentsWithPowers,
      evalWithPowers, Function.update, K.pow_neg_one] at hx
    have he := hx.1
    exact (mem_realIncompleteGammaDomain_iff_pos hn).1 ((hh [env "n", env "b" * x]).2.1 he)
  have cond (η : String → ℝ) (ηhc : ∀ c ∈ rubi08_06Rule006IncompleteGammaOverXClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c)
      (hpos : 0 < η "b") : ∀ c ∈ rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
    simp [rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, rubi08_06Rule006IncompleteGammaOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at ηhc ⊢
    tauto
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hprod.self_of_nhds)) with hb | hb
  · let ρ := Function.update env "b" (-env "b")
    let η := ρ
    have hpos : ∀ᶠ x in 𝓝 t, x < 0 := hprod.mono fun x hx => neg_of_mul_pos_right hx hb.le
    have ρc : ∀ c ∈ rubi08_06Rule006IncompleteGammaOverXClosedForm.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
      simpa [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, η, ρ, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hc
    have href : Filter.Tendsto (fun x : ℝ => -x) (𝓝 (-t)) (𝓝 t) := by
      simpa using (continuous_neg.continuousAt (x := -t)).tendsto
    have hsource : ∀ᶠ x in 𝓝 (-t), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update η "x" x) rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate.body := by
      have H := href.eventually hF
      simpa [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul] using H
    have h := rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate_holds_real.2 E hE η (cond η ρc (by simpa [η, ρ])) (-t) hsource
    have hdomain := (show Filter.Tendsto (fun x : ℝ => -x) (𝓝 t) (𝓝 (-t)) from continuous_neg.continuousAt.tendsto).eventually h.1
    refine ⟨?_, ?_⟩
    · filter_upwards [hdomain, hpos] with x hx hneg
      simpa [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        Function.update, mul_neg, neg_mul, abs_of_neg hneg] using hx
    · have hderiv := h.2.comp t (hasDerivAt_id' t).neg
      refine (hderiv.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
          evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul, Function.comp_def]
      · filter_upwards [hpos] with x hx
        simp [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, evalArgumentsWithPowers,
          Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update,
          mul_neg, neg_mul, abs_of_neg hx, Function.comp_def]
  · have hpos : ∀ᶠ x in 𝓝 t, 0 < x := hprod.mono fun x hx => pos_of_mul_pos_right hx hb.le
    have h := rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate_holds_real.2 E hE env (cond env hc hb) t hF
    refine ⟨?_, h.2.congr_of_eventuallyEq ?_⟩
    · filter_upwards [h.1, hpos] with x hx hp
      simpa [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hp] using hx
    · filter_upwards [hpos] with x hx
      simp [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs, rubi08_06Rule006IncompleteGammaOverXClosedForm, rubi08_06Rule006IncompleteGammaOverXClosedFormNondegenerate, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hx]

/-- The absolute-log result covers every written source point, not just the positive half-line. -/
theorem rubi08_06Rule002IncompleteGammaOverXClosedForm_covered_by_variants_real :
    rubi08_06Rule002IncompleteGammaOverXClosedForm.CoveredByVariants
      rubi08_06Rule002IncompleteGammaOverXClosedForm.heads [rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs] .real := by
  apply CalculusRule.covered_by_result_replacement_real _ _ rfl rfl
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi08_06Rule002IncompleteGammaOverXClosedFormWithLogAbs_holds_real.1
  exact ⟨E, logAbsSample002, -1, hE, logAbsSample002_source E hE⟩

/-- The absolute-log result covers every written source point, not just the positive half-line. -/
theorem rubi08_06Rule006IncompleteGammaOverXClosedForm_covered_by_variants_real :
    rubi08_06Rule006IncompleteGammaOverXClosedForm.CoveredByVariants
      rubi08_06Rule006IncompleteGammaOverXClosedForm.heads [rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs] .real := by
  apply CalculusRule.covered_by_result_replacement_real _ _ rfl rfl
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi08_06Rule006IncompleteGammaOverXClosedFormWithLogAbs_holds_real.1
  exact ⟨E, logAbsSample006, -1, hE, logAbsSample006_source E hE⟩

end OSR.Rubi
