module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule035CosPowerTimesLinearInSinOverLinearInSinExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Linear sine weights and denominators without selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written formula with only its algebraic and denominator conditions. -/
def rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions"
  conditions := [.eq (.app2 .mul (.app2 .mul (.var "d") (.var "m")) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0)] }

theorem rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions, rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn2, hn5, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hg := (mul_ne_zero_iff.mp hb10).1
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : m + p + 1 = w1 at *
  rcases he1 with (hd | hm) | h
  · subst d
    field_simp
    subst hw1 hz1 hz2
    ring
  · subst m
    field_simp
    subst hw1 hz1 hz2
    ring
  · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 h)
    · field_simp
      subst hw1 hz1 hz2
      grind
    · field_simp
      subst hw1 hz1 hz2
      grind

theorem rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule028CosPowerTimesPowerOfLinearInSinTimesLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The written formula with only its algebraic and denominator conditions. -/
def rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions : CalculusRule := { rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate with
  id := "integration.rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0)] }

theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions.conditions
      rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions.body
      rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions.result rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions, rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
  generalize P.pow (g * I.cos (e + f * t)) p = U
  generalize I.sin (e + f * t) = sn at *
  field_simp
  ring

theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions_holds_real : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions_holds_complex : rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule035CosPowerTimesLinearInSinOverLinearInSinExpansionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
