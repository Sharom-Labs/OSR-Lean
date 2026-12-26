module

public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule019TanPowerTimesPowerOfTrinomialInTanSubstitution
public import OSR.Rubi.Chapter04.Section04_03_09.ProofsRule020CotPowerTimesPowerOfTrinomialInCotSubstitution
public import OSR.Toolkit.RuleApplicability
public import OSRTest.Witnesses.SampleValues

@[expose] public section
noncomputable section

/-! Points where rules 19 and 20 of section 4.3.9 apply. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_09_rule019_applies_at_scaled_phase (R : Type) [NontriviallyNormedField R] [CharZero R] (I : FieldInterpretation R)
    (phase : R) (near : ∀ᶠ w in 𝓝 phase, I.tanDefined w) :
    RuleAppliesAt I Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate (_root_.OSR.Toolkit.sampleOnesWithGivenPhase phase) 0 := by
  have it := (I.toInt?_eq (2:R) 2).2 (by norm_num)
  have io := (I.toInt?_eq (1:R) 1).2 (by norm_num)
  constructor
  · norm_num [Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate, Condition.Holds, Defined, eval, _root_.OSR.Toolkit.sampleOnesWithGivenPhase,it,io]
  · have near0 : ∀ᶠ w in 𝓝 (0:R), I.tanDefined (phase+w) := by
      have c : Tendsto (fun w:R => phase+w) (𝓝 0) (𝓝 phase) := by
        have cont : ContinuousAt (fun w:R => phase+w) 0 := continuousAt_const.add continuousAt_id
        simpa using cont.tendsto
      exact c.eventually near
    filter_upwards [near0] with w hw
    norm_num [Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Defined,eval,_root_.OSR.Toolkit.sampleOnesWithGivenPhase,it,io,hw]

theorem rubi04_03_09_rule020_applies_at_scaled_phase (R : Type) [NontriviallyNormedField R] [CharZero R] (I : FieldInterpretation R)
    (phase : R) (near : ∀ᶠ w in 𝓝 phase, (I.fnDefined .cot) w) :
    RuleAppliesAt I Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate (_root_.OSR.Toolkit.sampleOnesWithGivenPhase phase) 0 := by
  have it := (I.toInt?_eq (2:R) 2).2 (by norm_num)
  have io := (I.toInt?_eq (1:R) 1).2 (by norm_num)
  constructor
  · norm_num [Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate, Condition.Holds, Defined, eval, _root_.OSR.Toolkit.sampleOnesWithGivenPhase,it,io]
  · have near0 : ∀ᶠ w in 𝓝 (0:R), (I.fnDefined .cot) (phase+w) := by
      have c : Tendsto (fun w:R => phase+w) (𝓝 0) (𝓝 phase) := by
        have cont : ContinuousAt (fun w:R => phase+w) 0 := continuousAt_const.add continuousAt_id
        simpa using cont.tendsto
      exact c.eventually near
    filter_upwards [near0] with w hw
    norm_num [Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Defined,eval,_root_.OSR.Toolkit.sampleOnesWithGivenPhase,it,io,hw]

end

end OSR.Toolkit
