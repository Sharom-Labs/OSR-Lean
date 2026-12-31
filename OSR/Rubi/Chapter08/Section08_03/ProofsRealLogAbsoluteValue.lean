module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.StatedRules003To005
public import OSR.Toolkit.ResultOnlyCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.ProofsRules003To005OfExpIntegralEInClosedForm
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

private def logAbsSample003 : String → ℝ := fun _ => -1

private theorem logAbsSample003_source (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi08_03Rule003ExpIntegralEOverXClosedForm.heads) :
    (CoverageReading.real E).SourceAt rubi08_03Rule003ExpIntegralEOverXClosedForm logAbsSample003 (-1) := by
  have hh := hE Heads.expIntegralE (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE] at hh
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, rubi08_03Rule003ExpIntegralEOverXClosedForm, logAbsSample003, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, half_not_integer]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    have he : E.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [1, -u] := (hh [1, -u]).2.2 (Or.inl (by linarith))
    real_defined [CoverageReading.real, rubi08_03Rule003ExpIntegralEOverXClosedForm, logAbsSample003, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, he, hu, hu.ne,
      show 0 < -u by linarith]

/-- At `b=x=-1`, the source argument is positive but the result calls `log(-1)`. -/
theorem rubi08_03Rule003ExpIntegralEOverXClosedForm_not_holds_real :
    ¬ rubi08_03Rule003ExpIntegralEOverXClosedForm.HoldsForAllExponentsWithHeads rubi08_03Rule003ExpIntegralEOverXClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hs := logAbsSample003_source E hE
  have hold := h.2 E hE
  change rubi08_03Rule003ExpIntegralEOverXClosedForm.HoldsOnDomain _ _ _ _ rubi08_03Rule003ExpIntegralEOverXClosedForm.body at hold
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_03Rule003ExpIntegralEOverXClosedForm) rfl logAbsSample003 (-1) hs.1 hs.2 ?_ hold
  · real_defined [CoverageReading.real, rubi08_03Rule003ExpIntegralEOverXClosedForm, logAbsSample003, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]

/-- Use the real logarithm of `|x|`, leaving the source and other result terms intact. -/
def rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs : CalculusRule :=
  { rubi08_03Rule003ExpIntegralEOverXClosedForm with
    id := "integration.rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs"
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "x")) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 3), (.int 1), (.int 1), (.int 1), (.int 2), (.int 2), (.int 2), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "gamma"⟩ (.args []))) (.app1 .ln (.app1 .abs (.var "x"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.int 2) (.int (-1)))) (.pow (.app1 .ln (.app2 .mul (.var "b") (.var "x"))) (.int 2)))) }

noncomputable def rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs.heads : List HeadSemantics := rubi08_03Rule003ExpIntegralEOverXClosedForm.heads

private def logAbsSample005 : String → ℝ := fun s => if s = "m" then 1/2 else if s = "n" then -(1/2) else -1

private theorem logAbsSample005_source (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads) :
    (CoverageReading.real E).SourceAt rubi08_03Rule005XPowerTimesExpIntegralEClosedForm logAbsSample005 (-1) := by
  have hh := hE Heads.expIntegralE (.tail _ (.head _)) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE] at hh
  refine ⟨?_, ?_⟩
  · real_defined [CoverageReading.real, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, logAbsSample005, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, half_not_integer]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with u hu
    have he : E.headDefined ⟨"rubi1", "ExpIntegralE"⟩ [-(1/2), -u] := (hh [-(1/2), -u]).2.2 (Or.inl (by linarith))
    real_defined [CoverageReading.real, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, logAbsSample005, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, he, hu, hu.ne,
      show 0 < -u by linarith]

/-- At `m=1/2`, `n=-1/2`, `d=-1`, and `b=x=-1`, the source argument is positive but the result calls `log(-1)`. -/
theorem rubi08_03Rule005XPowerTimesExpIntegralEClosedForm_not_holds_real :
    ¬ rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.HoldsForAllExponentsWithHeads rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hs := logAbsSample005_source E hE
  have hold := h.2 E hE
  change rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.HoldsOnDomain _ _ _ _ rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.body at hold
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi08_03Rule005XPowerTimesExpIntegralEClosedForm) rfl logAbsSample005 (-1) hs.1 hs.2 ?_ hold
  · real_defined [CoverageReading.real, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, logAbsSample005, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]

/-- Use the real logarithm of `|x|`, leaving the source and other result terms intact. -/
def rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs : CalculusRule :=
  { rubi08_03Rule005XPowerTimesExpIntegralEClosedForm with
    id := "integration.rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.head ⟨"hypergeo0", "gamma"⟩ (.args [(.app2 .add (.var "m") (.int 1))]))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "b") (.var "x")) (.var "m"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.head ⟨"rubi1", "HypergeometricPFQ"⟩ (.args [(.int 2), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "x"))]))) (.pow (.app2 .mul (.var "d") (.pow (.app2 .add (.var "m") (.int 1)) (.int 2))) (.int (-1))))) }

noncomputable def rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs.heads : List HeadSemantics := rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads

/-- Reflection across zero supplies the missing real half-line. -/
theorem rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs_holds_real :
    rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs.HoldsForAllExponentsWithHeads rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs.heads .real := by
  refine ⟨rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate_holds_real.1, fun E hE env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hnegOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hpneg (u : ℝ) : (PowerExtension.realWithHeads E).powDefined u (-1) ↔ u ≠ 0 := by
    refine ⟨fun h => K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr h), fun h => ?_⟩
    exact Or.inr ⟨h, -1, by norm_num⟩
  have hh := hE Heads.expIntegralE (.head _) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE] at hh
  have hn (k : ℕ) : (1 : ℝ) ≠ -(k : ℝ) := by have := Nat.cast_nonneg (α := ℝ) k; linarith
  have hprod : ∀ᶠ x : ℝ in 𝓝 t, 0 < env "b" * x := hF.mono fun x hx => by
    simp [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs, rubi08_03Rule003ExpIntegralEOverXClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.args, evalArgumentsWithPowers,
      evalWithPowers, Function.update, K.pow_neg_one] at hx
    have he := hx.1
    exact show 0 < env "b" * x from (match (hh [1, env "b" * x]).2.1 he with
      | Or.inl hp => hp
      | Or.inr ⟨_, k, hk⟩ => (hn k hk).elim)
  have cond (η : String → ℝ) (ηhc : ∀ c ∈ rubi08_03Rule003ExpIntegralEOverXClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c)
      (hpos : 0 < η "b") : ∀ c ∈ rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
    simp [rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, rubi08_03Rule003ExpIntegralEOverXClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at ηhc ⊢
    tauto
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hprod.self_of_nhds)) with hb | hb
  · let ρ := Function.update env "b" (-env "b")
    let η := ρ
    have hpos : ∀ᶠ x in 𝓝 t, x < 0 := hprod.mono fun x hx => neg_of_mul_pos_right hx hb.le
    have ρc : ∀ c ∈ rubi08_03Rule003ExpIntegralEOverXClosedForm.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
      simpa [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs, rubi08_03Rule003ExpIntegralEOverXClosedForm, η, ρ, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hc
    have href : Filter.Tendsto (fun x : ℝ => -x) (𝓝 (-t)) (𝓝 t) := by
      simpa using (continuous_neg.continuousAt (x := -t)).tendsto
    have hsource : ∀ᶠ x in 𝓝 (-t), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update η "x" x) rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate.body := by
      have H := href.eventually hF
      simpa [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs, rubi08_03Rule003ExpIntegralEOverXClosedForm, rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul] using H
    have h := rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate_holds_real.2 E hE η (cond η ρc (by simpa [η, ρ])) (-t) hsource
    have hdomain := (show Filter.Tendsto (fun x : ℝ => -x) (𝓝 t) (𝓝 (-t)) from continuous_neg.continuousAt.tendsto).eventually h.1
    refine ⟨?_, ?_⟩
    · filter_upwards [hdomain, hpos] with x hx hneg
      simpa [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs, rubi08_03Rule003ExpIntegralEOverXClosedForm, rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        Function.update, mul_neg, neg_mul, abs_of_neg hneg] using hx
    · have hderiv := h.2.comp t (hasDerivAt_id' t).neg
      refine (hderiv.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs, rubi08_03Rule003ExpIntegralEOverXClosedForm, rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
          evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul, Function.comp_def]
      · filter_upwards [hpos] with x hx
        simp [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs, rubi08_03Rule003ExpIntegralEOverXClosedForm, rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, evalArgumentsWithPowers,
          Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update,
          mul_neg, neg_mul, abs_of_neg hx, Function.comp_def, add_comm]
  · have hpos : ∀ᶠ x in 𝓝 t, 0 < x := hprod.mono fun x hx => pos_of_mul_pos_right hx hb.le
    have h := rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate_holds_real.2 E hE env (cond env hc hb) t hF
    refine ⟨?_, h.2.congr_of_eventuallyEq ?_⟩
    · filter_upwards [h.1, hpos] with x hx hp
      simpa [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs, rubi08_03Rule003ExpIntegralEOverXClosedForm, rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hp] using hx
    · filter_upwards [hpos] with x hx
      simp [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs, rubi08_03Rule003ExpIntegralEOverXClosedForm, rubi08_03Rule003ExpIntegralEOverXClosedFormNondegenerate, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hx]

/-- Reflection across zero supplies the missing real half-line. -/
theorem rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs_holds_real :
    rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs.HoldsForAllExponentsWithHeads rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs.heads .real := by
  refine ⟨rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate_holds_real.1, fun E hE env hc t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have hnegOne : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hpneg (u : ℝ) : (PowerExtension.realWithHeads E).powDefined u (-1) ↔ u ≠ 0 := by
    refine ⟨fun h => K.ne_zero_of_ne_zero_or_powDefined_neg_one (.inr h), fun h => ?_⟩
    exact Or.inr ⟨h, -1, by norm_num⟩
  have hh := hE Heads.expIntegralE (.tail _ (.head _)) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.expIntegralE] at hh
  have hm : ¬ ∃ k, intValue? (env "m") = some k := by
    simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, evalWithPowers] at hc
    exact fun ⟨k, hk⟩ => hc.2.1 k hk
  have hn : ∀ k : ℕ, env "n" ≠ - (k : ℝ) := by
    intro k he
    have hb : env "m" + env "n" = 0 := by
      simpa [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, evalWithPowers] using hc _ (List.mem_cons_self)
    refine hm ⟨k, (intValue?_eq_some_iff _ _).2 ?_⟩
    push_cast
    linarith
  have hprod : ∀ᶠ x : ℝ in 𝓝 t, 0 < env "b" * x := hF.mono fun x hx => by
    simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.args, evalArgumentsWithPowers,
      evalWithPowers, Function.update, K.pow_neg_one] at hx
    have he := hx.2
    exact show 0 < env "b" * x from (match (hh [env "n", env "b" * x]).2.1 he with
      | Or.inl hp => hp
      | Or.inr ⟨_, k, hk⟩ => (hn k hk).elim)
  have cond (η : String → ℝ) (ηhc : ∀ c ∈ rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c)
      (hpos : 0 < η "b") : ∀ c ∈ rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
    simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at ηhc ⊢
    tauto
  rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hprod.self_of_nhds)) with hb | hb
  · let ρ := Function.update env "b" (-env "b")
    let η := (Function.update ρ "d" (-env "d"))
    have hpos : ∀ᶠ x in 𝓝 t, x < 0 := hprod.mono fun x hx => neg_of_mul_pos_right hx hb.le
    have ρc : ∀ c ∈ rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) η c := by
      simpa [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, η, ρ, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hc
    have href : Filter.Tendsto (fun x : ℝ => -x) (𝓝 (-t)) (𝓝 t) := by
      simpa using (continuous_neg.continuousAt (x := -t)).tendsto
    have hsource : ∀ᶠ x in 𝓝 (-t), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update η "x" x) rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate.body := by
      have H := href.eventually hF
      simpa [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul] using H
    have h := rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate_holds_real.2 E hE η (cond η ρc (by simpa [η, ρ])) (-t) hsource
    have hdomain := (show Filter.Tendsto (fun x : ℝ => -x) (𝓝 t) (𝓝 (-t)) from continuous_neg.continuousAt.tendsto).eventually h.1
    refine ⟨?_, ?_⟩
    · filter_upwards [hdomain, hpos] with x hx hneg
      simpa [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, η, ρ, DefinedWithPowers, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, DefinedArgumentsWithPowers,
        evalArgumentsWithPowers, Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        Function.update, mul_neg, neg_mul, abs_of_neg hneg] using hx
    · have hderiv := h.2.comp t (hasDerivAt_id' t).neg
      have hderiv := hderiv.neg
      refine (hderiv.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne,
          evalArgumentsWithPowers, Expr.args, Function.update, mul_neg, neg_mul, Function.comp_def]
      · filter_upwards [hpos] with x hx
        simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, η, ρ, evalWithPowers, K.pow_neg_one, hpneg, hnegOne, evalArgumentsWithPowers,
          Expr.args, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update,
          mul_neg, neg_mul, abs_of_neg hx, Function.comp_def, add_comm]
  · have hpos : ∀ᶠ x in 𝓝 t, 0 < x := hprod.mono fun x hx => pos_of_mul_pos_right hx hb.le
    have h := rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate_holds_real.2 E hE env (cond env hc hb) t hF
    refine ⟨?_, h.2.congr_of_eventuallyEq ?_⟩
    · filter_upwards [h.1, hpos] with x hx hp
      simpa [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hp] using hx
    · filter_upwards [hpos] with x hx
      simp [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs, rubi08_03Rule005XPowerTimesExpIntegralEClosedForm, rubi08_03Rule005XPowerTimesExpIntegralEClosedFormNondegenerate, evalWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, abs_of_pos hx]

/-- The absolute-log result covers every written source point, not just the positive half-line. -/
theorem rubi08_03Rule003ExpIntegralEOverXClosedForm_covered_by_variants_real :
    rubi08_03Rule003ExpIntegralEOverXClosedForm.CoveredByVariants
      rubi08_03Rule003ExpIntegralEOverXClosedForm.heads [rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs] .real := by
  apply CalculusRule.covered_by_result_replacement_real _ _ rfl rfl
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi08_03Rule003ExpIntegralEOverXClosedFormWithLogAbs_holds_real.1
  exact ⟨E, logAbsSample003, -1, hE, logAbsSample003_source E hE⟩

/-- The absolute-log result covers every written source point, not just the positive half-line. -/
theorem rubi08_03Rule005XPowerTimesExpIntegralEClosedForm_covered_by_variants_real :
    rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.CoveredByVariants
      rubi08_03Rule005XPowerTimesExpIntegralEClosedForm.heads [rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs] .real := by
  apply CalculusRule.covered_by_result_replacement_real _ _ rfl rfl
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi08_03Rule005XPowerTimesExpIntegralEClosedFormWithLogAbs_holds_real.1
  exact ⟨E, logAbsSample005, -1, hE, logAbsSample005_source E hE⟩

end OSR.Rubi
