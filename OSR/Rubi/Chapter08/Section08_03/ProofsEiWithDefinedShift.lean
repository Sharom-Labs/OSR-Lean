module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_03.ProofsRules001To024OfExpIntegralE
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # The written real Ei power shift, on its source chart -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- At a defined source power the shifted real powers have exactly this domain. -/
theorem real_written_power_shift_iff {u m q : ℝ} (h : PowerExtension.real.powDefined u m) :
    PowerExtension.real.powDefined u q ∧ PowerExtension.real.powDefined u (m + q) ↔
      0 < u ∨ ∃ j : ℤ, q = j := by
  constructor
  · rintro ⟨h₁, _⟩
    exact h₁.imp id And.right
  · rintro (hp | ⟨j, rfl⟩)
    · exact ⟨.inl hp, .inl hp⟩
    · exact ⟨PowerDerivativeLaws.real.int_defined _ _ (PowerDerivativeLaws.real.ne_zero _ _ h),
        PowerDerivativeLaws.real.defined_of_eq_add_int j h rfl⟩

def eiShift : Expr := .app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")

def eiScaledBase : Expr := .app2 .mul (.var "e") (.var "x")

def eiSourcePositive : Condition :=
  .pred ⟨"osr1", "above"⟩ "x"
    (.args [.app2 .add eiScaledBase (.app2 .mul (.int 0) rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.body), .int 0]) (.args [])

/-- Keep the printed shifted powers, with the exact shift test over the real source. -/
def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift : CalculusRule := { rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction with
  id := "integration.rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift"
  legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:22"
  conditions := rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.conditions ++ [.or (.int eiShift) eiSourcePositive] }

noncomputable def rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift.heads : List HeadSemantics :=
  [Heads.expIntegralEi, Heads.differByPositiveReal]

private theorem ei_shift_defined_near (E : HeadInterpretation ℝ)
    (hA : E.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    {env : String → ℝ} {t : ℝ}
    (hc : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (.or (.int eiShift) eiSourcePositive))
    (hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" x) rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction.body) :
    ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (env "e" * x) (env "b" * env "d" * env "n") ∧
      PowerExtension.real.powDefined (env "e" * x) (env "m" + env "b" * env "d" * env "n") := by
  have hPow := rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_power_defined_of_integrand_defined hF
  rcases hc with hc | hc
  · have hi : ∃ j : ℤ, env "b" * env "d" * env "n" = j := by
      simpa [eiShift, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] using hc
    exact hPow.mono fun _ h => (real_written_power_shift_iff h).2 (.inr hi)
  · obtain ⟨-, -, hc⟩ := hc
    replace hc := (hA _ _).1 hc
    filter_upwards [hF, hPow] with x hx hp
    obtain ⟨r, hr, heq⟩ := hc x (by exact ⟨by simp [DefinedWithPowers, eiScaledBase], ⟨trivial, hx⟩⟩) trivial
    have hpos : 0 < env "e" * x := by
      have heq' : env "e" * x = r := by simpa [eiScaledBase, evalWithPowers] using heq
      rwa [heq']
    exact (real_written_power_shift_iff hp).2 (.inl hpos)

theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift.heads rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift.heads, Heads.expIntegralEi, Heads.differByPositiveReal],
      fun E hE env hcs t hF => ?_⟩
  have hei := Section08_03.expIntegralEi_integralFunctionDerivativeLaws_real
    (hE.of_single_head (by simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift.heads]))
  have hA := hE Heads.differByPositiveReal (by simp [rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift.heads]) _ rfl
  have hq := ei_shift_defined_near E hA (hcs _ (List.mem_append_right _ (by simp))) hF
  exact rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReduction_result_hasDerivAt_integrand (PowerDerivativeLaws.realWithHeads E)
    (PowerAlgebraLaws.real_with_heads E) (TrigAndExpLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)
    hei (fun u w (h : 0 < u) => ⟨.inl h, Real.rpow_def_of_pos h w⟩) (fun _ h => h)
    (fun c hc => hcs c (List.mem_append_left _ hc)) hF hq

/-- At `x = 1`, a nonintegral shift works with the formerly excluded integral order `m = 2`. -/
theorem rubi08_03Rule023XPowerTimesExpIntegralEiOfLinearInLogOfXPowerReductionWithDefinedShift_instance :
    PowerExtension.real.powDefined (1 : ℝ) 2 ∧ PowerExtension.real.powDefined (1 : ℝ) (1 / 2) ∧
      PowerExtension.real.powDefined (1 : ℝ) (2 + 1 / 2) := by
  exact ⟨.inl zero_lt_one, (real_written_power_shift_iff (.inl zero_lt_one)).2 (.inl zero_lt_one)⟩

/-- An integral source order alone is not sufficient at a negative base. -/
theorem ei_half_shift_undefined_on_negative_base :
    ¬ PowerExtension.real.powDefined (-1 : ℝ) (1 / 2) := by
  rintro (h | ⟨_, k, hk⟩)
  · norm_num at h
  · exact one_half_ne_int k hk

/-- The signed chart is admitted as well when the actual shift is integral. -/
theorem ei_integral_shift_defined_on_negative_base :
    PowerExtension.real.powDefined (-1 : ℝ) (3 : ℝ) ∧
      PowerExtension.real.powDefined (-1 : ℝ) (2 + 3 : ℝ) := by
  have h : PowerExtension.real.powDefined (-1 : ℝ) (2 : ℝ) :=
    .inr ⟨by norm_num, 2, by norm_num⟩
  exact (real_written_power_shift_iff h).2 (.inr ⟨3, by norm_num⟩)

end OSR.Rubi
