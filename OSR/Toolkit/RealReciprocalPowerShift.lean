module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.RealPowers
import OSR.FractionalPower.RealCounterexample

@[expose] public section

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample Filter Topology

/-- Interpret the free function factor as the everywhere-defined constant one. -/
noncomputable def reciprocalSampleHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.ofList [] with fn := fun _ _ => 1, fnDefined := fun _ _ => True }

/-- Witness with opposite scale signs and a half-integer shift. -/
noncomputable def reciprocalSample (s : String) : ℝ :=
  if s = "a" then 0 else if s = "m" then 1 / 2 else if s = "d" then -1 else 1

theorem eventually_trig_positive : ∀ᶠ v in 𝓝 (1 : ℝ), 0 < Real.sin v ∧ 0 < Real.cos v :=
  (Real.continuous_sin.continuousAt.eventually (lt_mem_nhds sin_one_pos)).and
    (Real.continuous_cos.continuousAt.eventually (lt_mem_nhds Real.cos_one_pos))

theorem not_holds_reciprocal_normalization {r : CalculusRule} {hs : List HeadSemantics}
    (h : reciprocalSampleHeads.Admits HeadSemantics.real hs) (hcut : r.offCutReal = [])
    (hex : r.excluded = []) (hshape : r.shape = .antiderivRec)
    (hc : ∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation reciprocalSampleHeads)
     (PowerExtension.realWithHeads reciprocalSampleHeads) reciprocalSample c)
    (hF : ∀ᶠ v in 𝓝 (1 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation reciprocalSampleHeads)
     (PowerExtension.realWithHeads reciprocalSampleHeads) (Function.update reciprocalSample r.x v) r.body)
    (i : String × Expr) (hi : i ∈ r.integrals)
    (hG : ¬ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation reciprocalSampleHeads)
     (PowerExtension.realWithHeads reciprocalSampleHeads) (Function.update reciprocalSample r.x 1) i.2) :
    ¬ r.HoldsForAllExponentsWithHeads hs .real := by
  intro H
  have hr := H.2 _ h
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, hcut, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hex,
    CalculusRule.HoldsForIntegrandWithPowers, hshape] at hr
  exact hG ((hr reciprocalSample hc 1 hF).1 i hi).self_of_nhds

/-- On the source domain of a reciprocal normalization, the guard is exactly the
condition for the shifted power to have a real value. -/
theorem reciprocal_shift_defined_iff {A B c d m n : ℝ} (hab : A * B = c * d)
    (hm : RealPowerIsDefined A m) (hn : RealPowerIsDefined B n) :
    RealPowerIsDefined B (n - m) ↔ (∃ k : ℤ, m = k) ∨ 0 < c * d := by
  by_cases hb : 0 < B
  · refine ⟨fun _ => ?_, fun _ => Or.inl hb⟩
    rcases hm with ha | ⟨_, hmi⟩
    · exact Or.inr (hab ▸ mul_pos ha hb)
    · exact Or.inl hmi
  · have ⟨hbn, k, hk⟩ := hn.resolve_left hb
    have hbneg : B < 0 := lt_of_le_of_ne (le_of_not_gt hb) hbn
    constructor
    · intro h
      obtain ⟨_, j, hj⟩ := h.resolve_left hb
      exact Or.inl ⟨k - j, by push_cast; linarith⟩
    · rintro (⟨j, hj⟩ | hcd)
      · exact Or.inr ⟨hbn, k - j, by push_cast; rw [hk, hj]⟩
      · have ha : A < 0 := by
          by_contra! h
          exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos h hbneg.le)) (hab.symm ▸ hcd)
        obtain ⟨_, j, hj⟩ := hm.resolve_left (not_lt_of_ge ha.le)
        exact Or.inr ⟨hbn, k - j, by push_cast; rw [hk, hj]⟩

end OSR.Toolkit
