module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRule007PowerOfLinearInTanTimesLinearInTanReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRule008PowerOfLinearInTanTimesLinearInTanReduction
public import OSR.Rubi.Chapter04.Section04_03_02_01.ProofsRule023PowerOfLinearInTanTimesSquareOfLinearInTanReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- #7: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.var "f") (.int 0),
      .ne (.var "m") (.int 0)] }

theorem rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  field_simp
  subst hz2
  clear hn3 hn4 hb20
  grind


theorem rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule007PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


/-- #8: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors, rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4, hn5⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw2 hw3 hz2
  clear hn3 hn4 hn5 hb20
  grind


theorem rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule008PowerOfLinearInTanTimesLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


/-- #23: keep only conditions used by the written formula. -/
def rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.var "b") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0),
      .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors, rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3⟩ := hF
  obtain ⟨hn3, hn4, hn5, hn6⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (e + f * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (e + f * t)) m = V
  generalize I.tan (e + f * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw2 : a ^ 2 + b ^ 2 = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw2 hw3 hz2
  clear hn3 hn4 hn5 hn6 hb20
  grind


theorem rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule023PowerOfLinearInTanTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


end OSR.Rubi
