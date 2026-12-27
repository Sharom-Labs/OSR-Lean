module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
import OSR.Rubi.Chapter04.Section04.Lemmas

@[expose] public section
noncomputable section

/-! # Real reciprocal trigonometric powers -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The real reciprocal powers have the same base signs and need no parameter conditions. -/
def rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests : CalculusRule := { rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting with
  id := "integration.rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.3 (a csc)^m (b sec)^n:12"
  conditions := [] }

theorem rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests_holds_real : rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests.conditions
    rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests.body rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests.result
      rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests.integrals
  intro env _ t hF
  simp [rubi04_01_00_03Rule012CscPowerTimesSecPowerRewritingWithoutSelectionTests, rubi04_01_00_03Rule012CscPowerTimesSecPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  simp only [fc.sec_eq, fc.csc_eq] at *
  have h5 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (a * FieldInterpretation.real.sin (e + f * x)) m :=
    h2.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  have h6 : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * FieldInterpretation.real.cos (e + f * x)) n :=
    h4.mono fun x h => by simpa using Section04.real_powDefined_mul_inv h
  have ng : ∀ u p : ℝ, PowerExtension.real.powDefined u p →
      PowerExtension.real.powDefined u (-p) ∧ PowerExtension.real.pow u (-p) = (PowerExtension.real.pow u p)⁻¹ := by
    intro u p h
    have := A.mul_int u p (-1) h
    simpa using this
  refine ⟨⟨h5.mono fun x h => (ng _ _ h).1, h6.mono fun x h => (ng _ _ h).1⟩,
    fun Φ h => ⟨⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩, h6⟩, ?_⟩⟩
  have p1 := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h5.self_of_nhds h2.self_of_nhds
  have p2 := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.cos (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add e))
    h6.self_of_nhds h4.self_of_nhds
  have p3 := (p1.fun_mul p2).congr_deriv (show _ = (0 : ℝ) by ring)
  have ef : (fun v => PowerExtension.real.pow (a * (FieldInterpretation.real.sin (e + f * v))⁻¹) m *
      PowerExtension.real.pow (b * (FieldInterpretation.real.cos (e + f * v))⁻¹) n * PowerExtension.real.pow
        (a * FieldInterpretation.real.sin (e + f * v)) m *
      PowerExtension.real.pow (b * FieldInterpretation.real.cos (e + f * v)) n) = fun v =>
      PowerExtension.real.pow (a * FieldInterpretation.real.sin (e + f * v)) m * PowerExtension.real.pow
        (a * (FieldInterpretation.real.sin (e + f * v))⁻¹) m *
      (PowerExtension.real.pow (b * FieldInterpretation.real.cos (e + f * v)) n *
        PowerExtension.real.pow (b * (FieldInterpretation.real.cos (e + f * v))⁻¹) n) := by
    funext v
    ring
  rw [← ef] at p3
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero p3 h ?_
  have n1 := A.ne_zero _ _ h5.self_of_nhds
  have n2 := A.ne_zero _ _ h6.self_of_nhds
  rw [(ng _ _ h5.self_of_nhds).2, (ng _ _ h6.self_of_nhds).2]
  field_simp

end OSR.Rubi
