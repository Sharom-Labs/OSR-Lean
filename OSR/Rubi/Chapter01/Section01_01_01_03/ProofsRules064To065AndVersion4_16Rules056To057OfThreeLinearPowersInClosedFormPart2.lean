module

public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules064To065AndVersion4_16Rules056To057
import OSR.FractionalPower.WithExt

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: complex counterexamples with coincident affine factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private def coincidentAffineSample (n p : ℂ) (s : String) : ℂ :=
  if s = "n" then n else if s = "p" then p else if s = "e" then 3 else 1

private theorem eventually_const_add_mem_slitPlane {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 (0 : ℂ), a + x ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun x : ℂ => a + x) 0 := by fun_prop
  exact h (Complex.isOpen_slitPlane.mem_nhds (by simpa using ha))

private theorem half_ne_intCast (k : ℤ) : (1 / 2 : ℂ) ≠ k := by
  intro h
  have h2 : (1 : ℂ) = 2 * (k : ℂ) := by linear_combination 2 * h
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

private theorem coincident_affine_sample_defined (E : HeadInterpretation ℂ) (n p : ℂ) :
    ∀ᶠ z in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update (coincidentAffineSample n p) "x" z)
      rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.body := by
  have h1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  have h3 : (3 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
  filter_upwards [eventually_const_add_mem_slitPlane h1, eventually_const_add_mem_slitPlane h3] with x hx hy
  simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, coincidentAffineSample,
    PowerExtension.complexWithHeads, hx, hy]

/-- With `a = b = c = d = f = m = 1`, `e = 3`, `n = (-1)`, `p = (-2)` and `x = 0`,
all three bases of the integrand are positive, but `b c - a d = 0` in the result. -/
theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule064ThreeLinearPowersClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := coincidentAffineSample (-1) (-2)
  have hc : ∀ c ∈ rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c := by
    norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, env, coincidentAffineSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_eq_some_iff, half_ne_intCast]
  have hF := coincident_affine_sample_defined E (-1) (-2)
  have bad := (h.2 E hE env hc 0 hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, env, coincidentAffineSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    K.pow_neg_one, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff] at bad

/-- With `a = b = c = d = f = m = 1`, `e = 3`, `n = (1 / 2)`, `p = (-7 / 2)` and `x = 0`,
all three bases of the integrand are positive, but `b c - a d = 0` in the result. -/
theorem rubi01_01_01_03Rule065ThreeLinearPowersClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.heads rubi01_01_01_03Rule065ThreeLinearPowersClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := coincidentAffineSample (1 / 2) (-7 / 2)
  have hc : ∀ c ∈ rubi01_01_01_03Rule065ThreeLinearPowersClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c := by
    norm_num [rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, env, coincidentAffineSample, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_eq_some_iff, half_ne_intCast]
  have hF := coincident_affine_sample_defined E (1 / 2) (-7 / 2)
  have bad := (h.2 E hE env hc 0 hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_01_01_03Rule065ThreeLinearPowersClosedForm, env, coincidentAffineSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    K.pow_neg_one, intValue?_eq_some_iff, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff] at bad

/-- The same coincident-factor counterexample applies to the version 4.16 formula. -/
theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm .complex :=
  rubi01_01_01_03Rule064ThreeLinearPowersClosedForm_not_holds_complex

/-- The same coincident-factor counterexample applies to the version 4.16 formula. -/
theorem rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm.heads rubi01_01_01_03Version4_16Rule057ThreeLinearPowersClosedForm .complex :=
  rubi01_01_01_03Rule065ThreeLinearPowersClosedForm_not_holds_complex

end OSR.Rubi
