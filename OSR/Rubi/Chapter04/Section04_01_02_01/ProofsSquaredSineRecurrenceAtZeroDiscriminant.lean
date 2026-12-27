module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRule025SinSquaredTimesPowerOfLinearInSinReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Affine sine recurrences without power or ordering selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence with just its formula conditions. -/
def rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate with
  id := "integration.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1)) (.int 0)] }

theorem rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.conditions
      rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.body
      rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.result rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions, rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hn1 : a ≠ 0 := by grind
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    ((h1.const_mul _).neg)).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * m + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind
  · field_simp
    subst hw1 hz1
    clear hn1 hn2 hn3 hg1 hb10
    grind

theorem rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_real : rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopyWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
