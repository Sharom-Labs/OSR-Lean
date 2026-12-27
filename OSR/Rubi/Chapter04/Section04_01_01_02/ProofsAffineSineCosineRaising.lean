module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRule026CosPowerTimesPowerOfLinearInSinReduction
public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules024To025OfCosPowerAndPowerOfLinearInSinByReduction
public import OSR.Rubi.Chapter04.Section04_01_01_02.ProofsRules027To028OfCosPowerAndPowerOfLinearInSinByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section

namespace OSR.Rubi
open OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The recurrence keeps the equations used by the identity and the divisors not forced by definedness. -/
def rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "f") (.int 0), .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hgn : g ≠ 0 := left_ne_zero_of_mul hb10
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬g ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb2m.self_of_nhds ((hs.const_mul _).const_add _))).mul
    ((hs.const_mul _).const_add _)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20, K.pow_add_two _ hb10, K.pow_add_neg_two _
    hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  clear hn2 hn4 hg1 hb10 hb20
  grind

theorem rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (⟨TrigAndExpLaws.real.sin, TrigAndExpLaws.real.cos, TrigAndExpLaws.real.sq⟩)

theorem rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule025CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (⟨TrigAndExpLaws.complex.sin, TrigAndExpLaws.complex.cos, TrigAndExpLaws.complex.sq⟩)

/-- The recurrence keeps the equations used by the identity and the divisors not forced by definedness. -/
def rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.var "m") (.var "p")) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hgn : g ≠ 0 := left_ne_zero_of_mul hb10
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hb1p.self_of_nhds
    (hc.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hb2m.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = V
  generalize P.pow (g * I.cos (e + f * t)) p = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : g * cs = z1 at *
  generalize hz2 : a + b * sn = z2 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + p = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  clear hn2 hn3 hb10 hb20
  grind

theorem rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (⟨TrigAndExpLaws.real.sin, TrigAndExpLaws.real.cos, TrigAndExpLaws.real.sq⟩)

theorem rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule026CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (⟨TrigAndExpLaws.complex.sin, TrigAndExpLaws.complex.cos, TrigAndExpLaws.complex.sq⟩)

/-- The recurrence keeps the equations used by the identity and the divisors not forced by definedness. -/
def rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.app2 .add (.var "m") (.int 1)) (.int 0), .ne (.var "f") (.int 0)] }

private theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.body
        rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.result
      rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionNondegenerate, rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hm, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.cos (e + f * x)) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬g = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => g * I.cos (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (g * I.cos (e + f * t)) (p + 1) = P.pow (g * I.cos (e + f * t)) p *
    (g * I.cos (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W1 at *
  generalize P.pow (g * I.cos (e + f * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W3 at *
  generalize P.pow (g * I.cos (e + f * t)) p = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_g : g ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * sn1 = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real (TrigAndExpLaws.real)

theorem rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_02Rule028CosPowerTimesPowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex (TrigAndExpLaws.complex)

end OSR.Rubi
