module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules046To047OfTwoPowersOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules048To050OfTwoPowersOfLinearInTanByReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRules051To052ByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #46: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .add (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors, rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule046TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn3, hn4, hn5, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2k := hb2.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2n.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4p.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, Toolkit.pow_add_neg_three K _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw3 : c ^ 2 + d ^ 2 = w3 at *
  generalize hw4 : n + 1 = w4 at *
  field_simp
  subst hw3 hw4 hz2 hz4
  clear hn3 hn4 hn5 hg1 hb20 hb40
  grind


theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule046TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


/-- #49: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors, rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule049TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn2, hn4, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw2  hw4 hz2 hz4
  clear hn2 hn4 hg1 hb20 hb40
  grind


theorem rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule049TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


/-- #51: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.var "f") (.int 0),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (-1))) (.int 0)] }

theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors, rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionNondegenerate, rubi04_03_02_01Rule051TwoPowersOfLinearInTanReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hn4, hg1⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.tan (e + f * v)) hb4.self_of_nhds
    ((ht.const_mul _).const_add _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20, K.pow_add_neg_one _ hb40]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize P.pow (c + d * I.tan (e + f * t)) n = W4
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hz4 : c + d * tn = z4 at *
  generalize hw4 : m + n + -1 = w4 at *
  field_simp
  subst hw4 hz2 hz4
  clear hn4 hg1 hb20 hb40
  grind


theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule051TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


end OSR.Rubi
