module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules001To042
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Exponential–trigonometric recurrences on the written domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Keep the written divisors and logarithm domain, without selecting a range of orders. -/
def rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_07_07Rule007ExpTimesSinPowerReduction with
  id := "integration.rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:7"
  conditions := [.defined (.app1 .ln (.var "F")), .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "n") (.int 2)) (.int 0)] }

theorem rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.conditions
      rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.body
        rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.result
      rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors, rubi04_07_07Rule007ExpTimesSinPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hlf1, hn3, hg2, hg3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.sin (d + e * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.sin (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add ((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.sin (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.sin (d + e * t)) (n + 2) = P.pow (I.sin (d + e * t)) n * (I.sin (d + e * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.sin (d + e * t)) (n + 1) = P.pow (I.sin (d + e * t)) n * (I.sin (d + e * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.sin (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.sin (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.sin (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

def rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.heads
      rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.heads], fun E _ =>
    let L := InterpretationLaws.realWithHeads E
    rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors_holds_of_laws _ _ L.pow L.fn L.alg⟩

theorem rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.heads
      rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors.heads], fun E _ =>
    let L := InterpretationLaws.complexWithHeads E
    rubi04_07_07Rule007ExpTimesSinPowerReductionWithWrittenDivisors_holds_of_laws _ _ L.pow L.fn L.alg⟩

/-- Keep the written divisors and logarithm domain, without selecting a range of orders. -/
def rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_07_07Rule008ExpTimesCosPowerReduction with
  id := "integration.rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:8"
  conditions := [.defined (.app1 .ln (.var "F")), .ne (.var "e") (.int 0),
    .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
    .ne (.app2 .add (.var "n") (.int 2)) (.int 0)] }

theorem rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.conditions
      rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.body
        rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.result
      rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors, rubi04_07_07Rule008ExpTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hlf1, hn3, hg2, hg3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (n + 2) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.cos (d + e * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.cos (d + e * v)) hd1.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v))
    (al.const_base F _ hlf1) ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => I.cos (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.cos (d + e * t)) (n + 2) = P.pow (I.cos (d + e * t)) n * (I.cos (d + e * t))
    ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 2 (by push_cast; ring)
  have hp2 : P.pow (I.cos (d + e * t)) (n + 1) = P.pow (I.cos (d + e * t)) n * (I.cos (d + e * t))
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (I.cos (d + e * t)) (n + 2) = W1 at *
  generalize P.pow (I.cos (d + e * t)) (n + 1) = W2 at *
  generalize P.pow (I.cos (d + e * t)) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  generalize hw1 : e ^ 2 * (n + 2) ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3
  grind

def rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.heads : List HeadSemantics := []

theorem rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.heads
      rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.heads], fun E _ =>
    let L := InterpretationLaws.realWithHeads E
    rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors_holds_of_laws _ _ L.pow L.fn L.alg⟩

theorem rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.heads
      rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors.heads], fun E _ =>
    let L := InterpretationLaws.complexWithHeads E
    rubi04_07_07Rule008ExpTimesCosPowerReductionWithWrittenDivisors_holds_of_laws _ _ L.pow L.fn L.alg⟩

/-- Keep the written divisors and logarithm domain, without selecting a range of orders. -/
def rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_07_07Rule013ExpTimesSecPowerReduction with
  id := "integration.rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:13"
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)] }

theorem rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors.conditions
      rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors.body rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors.result
      rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors, rubi04_07_07Rule013ExpTimesSecPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.sec_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.sec (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.sec (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.sec (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.sec (d + e * t)) n *
    (I.fn UnaryOperation.sec (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.sec (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.sec (d + e * t)) n *
    (I.fn UnaryOperation.sec (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  simp only [fc.sec_eq] at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow ((I.cos (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hb3_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors_holds_real : rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors_holds_complex : rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi04_07_07Rule013ExpTimesSecPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

/-- Keep the written divisors and logarithm domain, without selecting a range of orders. -/
def rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors : CalculusRule := { rubi04_07_07Rule014ExpTimesCscPowerReduction with
  id := "integration.rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:14"
  conditions := [.ne (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.pow (.var "n") (.int 2))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "c") (.int 2))) (.pow (.app1 .ln (.var "F")) (.int 2)))) (.int 0)] }

theorem rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors.conditions
      rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors.body rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors.result
      rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors, rubi04_07_07Rule014ExpTimesCscPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hlf1, hn1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := fc.csc_ne _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (d + e * x)) (n + 2) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.csc (d + e * x)) (n + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csc (d + e * v)) hb3.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => c * (a + b * v)) (al.const_base F _ hlf1)
    ((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.csc (d + e * v)) hd2.self_of_nhds
    (hasDerivAt_fun_comp (f := fun v => d + e * v) (Toolkit.hasDerivAt_fieldInterpretation_csc fc hb20) (((hasDerivAt_id' t).const_mul _).const_add
    _)))).fun_mul (hasDerivAt_fun_comp (f := fun v => d + e * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.csc (d + e * t)) (n + 1) = P.pow (I.fn UnaryOperation.csc (d + e * t)) n *
    (I.fn UnaryOperation.csc (d + e * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (I.fn UnaryOperation.csc (d + e * t)) (n + 2) = P.pow (I.fn UnaryOperation.csc (d + e * t)) n *
    (I.fn UnaryOperation.csc (d + e * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  simp only [fc.csc_eq] at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) (n + 1) = W1 at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) (n + 2) = W2 at *
  generalize P.pow ((I.sin (d + e * t))⁻¹) n = W3 at *
  generalize P.pow F (c * (a + b * t)) = W4 at *
  have hsc4 := fc.sq (d + e * t)
  generalize I.sin (d + e * t) = sn1 at *
  generalize I.cos (d + e * t) = cs1 at *
  generalize I.ln F = ln1 at *
  have hb3_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hb30
  generalize hw1 : e ^ 2 * n ^ 2 + b ^ 2 * c ^ 2 * I.ln (F) ^ 2 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors_holds_real : rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors_holds_complex : rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi04_07_07Rule014ExpTimesCscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex

end OSR.Rubi
