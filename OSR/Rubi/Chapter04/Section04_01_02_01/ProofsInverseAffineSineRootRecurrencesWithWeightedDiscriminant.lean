module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules044To045OfSqrtOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules046To049WithPowersOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Affine sine recurrences with vanishing weighted discriminants -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The written recurrence with only the formula conditions. -/
def rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int (-1))) (.int 0),
    .eq (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)] }

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate, rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb, hf, hn1, hq⟩ := hcs
  obtain ⟨hb1, hr, hr0⟩ := hF
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 :=
    hr0.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_neg_two h
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬2 * n + -1 = 0) ∧ ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∨
      P.powDefined (f * (2 * n + -1) * I.root (a + b * I.sin (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hRt := hRd.comp t ((hs.const_mul b).const_add a)
  have hden : f * (2 * n + -1) * I.root (a + b * I.sin (e + f * t)) 2 ≠ 0 := by
    have h1 := hg.self_of_nhds
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_neg_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.root (a + b * I.sin (e + f * t)) 2 = R at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear hden hg hRd hRt trig
  generalize hz1 : c + d * sn = z1 at *
  generalize hw1 : 2 * n + -1 = w1 at *
  field_simp
  subst hz1 hw1
  rw [show cs ^ 2 = 1 - sn ^ 2 by linear_combination hsc]
  rw [hR]
  have h : d * (a ^ 2 - b ^ 2) = 0 := by
    rcases hq with h | h
    · simp [h]
    · linear_combination d * h
  linear_combination -U * (c + d * sn) * h

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_root_sq_eq_and_hasDerivAt

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_root_sq_eq_and_hasDerivAt

/-- The written recurrence with only the formula conditions. -/
def rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions : CalculusRule := { rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions"
  conditions := [.ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .eq (.app2 .mul (.var "d") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0)] }

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.conditions
      rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.body
      rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.result rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions, rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate, rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb, hf, hn1, hcd, hq⟩ := hcs
  obtain ⟨hb1, hr, hr0⟩ := hF
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 :=
    hr0.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb1q := hb1.mono fun x h => K.defined_add_neg_two h
  have hg : ∀ᶠ x in 𝓝 t, ((¬f = 0 ∧ ¬n + 1 = 0) ∧ ¬c ^ 2 + -d ^ 2 = 0) ∧
      ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∨
      P.powDefined (f * (n + 1) * (c ^ 2 + -d ^ 2) * I.root (a + b * I.sin (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  have htwo : (2 : 𝕜) ≠ 0 := two_ne_zero
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hRt := hRd.comp t ((hs.const_mul b).const_add a)
  have hden : f * (n + 1) * (c ^ 2 + -d ^ 2) * I.root (a + b * I.sin (e + f * t)) 2 ≠ 0 := by
    have h1 := hg.self_of_nhds
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.root (a + b * I.sin (e + f * t)) 2 = R at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear hden hg hRd hRt trig
  generalize hz1 : c + d * sn = z1 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hz1 hw1
  rw [show cs ^ 2 = 1 - sn ^ 2 by linear_combination hsc]
  rw [hR]
  have h : d * (a ^ 2 - b ^ 2) = 0 := by
    rcases hq with h | h
    · simp [h]
    · linear_combination d * h
  field_simp
  linear_combination -U * (c + d * sn) * h

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_real : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_root_sq_eq_and_hasDerivAt

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_complex : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionWithDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_root_sq_eq_and_hasDerivAt

end OSR.Rubi
