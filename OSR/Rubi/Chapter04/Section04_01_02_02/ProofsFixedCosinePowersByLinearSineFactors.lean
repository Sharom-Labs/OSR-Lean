module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewriting
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansion
public import OSR.Rubi.Chapter04.Section04_01_02_02.ProofsRule086CosSquaredTimesTwoPowersOfLinearInSinRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Fixed cosine powers via a linear sine factor and its conjugate -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The expansion needs the discriminant equation but no order selection tests. -/
def rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation : CalculusRule := { rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingNondegenerate with
  id := "integration.rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation.conditions
      rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation.body
      rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation.result rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation, rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hn1 : b ≠ 0 := by
    intro h
    have ha : a = 0 := by simpa [h] using he1
    exact hb20 (by simp [h, ha])
  have hg1 : b ^ 2 ≠ 0 := pow_ne_zero 2 hn1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp [*]
    subst hz1 hz2
    grind
  · field_simp [*]
    subst hz1 hz2
    grind

theorem rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation_holds_real : rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation_holds_complex : rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule047CosSquaredTimesSinPowerTimesPowerOfLinearInSinRewritingWithDiscriminantEquation_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The expansion needs the discriminant equation but no order selection tests. -/
def rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation : CalculusRule := { rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionNondegenerate with
  id := "integration.rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation.conditions
      rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation.body
      rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation.result rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation, rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hn1 : b ≠ 0 := by
    intro h
    have ha : a = 0 := by simpa [h] using he1
    exact hb20 (by simp [h, ha])
  have hn2 : a ≠ 0 := by
    intro h
    exact hn1 (by simpa [h] using he1)
  have hn3 := (mul_ne_zero_iff.mp hb10).1
  have hg1 : ¬a ^ 2 = 0 := pow_ne_zero 2 hn2
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).neg).add (h2.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : d * sn = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp [*]
    subst hz1 hz2
    grind
  · field_simp [*]
    subst hz1 hz2
    grind

theorem rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation_holds_real : rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation_holds_complex : rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule048CosFourthPowerTimesSinPowerTimesPowerOfLinearInSinExpansionWithDiscriminantEquation_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- The expansion needs the discriminant equation but no order selection tests. -/
def rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation : CalculusRule := { rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate with
  id := "integration.rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation"
  conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)] }

theorem rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation.conditions
      rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation.body
      rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation.result rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation, rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have he1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hn1 : b ≠ 0 := by
    intro h
    have ha : a = 0 := by simpa [h] using he1
    exact hb10 (by simp [h, ha])
  have hg1 : b ^ 2 ≠ 0 := pow_ne_zero 2 hn1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp [*]
    subst hz1 hz2
    grind
  · field_simp [*]
    subst hz1 hz2
    grind

theorem rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation_holds_real : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation.HoldsForAllExponents .real :=
  rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation_holds_complex : rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_02Rule086CosSquaredTimesTwoPowersOfLinearInSinRewritingWithDiscriminantEquation_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

end OSR.Rubi
