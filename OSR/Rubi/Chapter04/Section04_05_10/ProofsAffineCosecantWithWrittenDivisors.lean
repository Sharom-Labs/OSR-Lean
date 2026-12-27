module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_10.ProofsRule005LinearPowerTimesCscSquaredReduction
public import OSR.Rubi.Chapter04.Section04_05_10.ProofsRule008LinearTimesCscPowerReduction
public import OSR.Rubi.Chapter04.Section04_05_10.ProofsRules009To010OfLinearPowerAndCscPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.Secant

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionNondegenerate with
    id := "integration.rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors"
    conditions := [.ne (.var "f") (.int 0)] }

theorem rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors.conditions
      rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors.body
      rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors.result rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors, rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  have hn1 := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hbk := hb2.mono fun x h => cotd _ h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd e f t hb2.self_of_nhds
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul hco).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10]
  generalize P.pow (c + d * t) m = U
  have hsc := cscr (e + f * t) hb2.self_of_nhds
  generalize I.fn .csc (e + f * t) = cn at *
  generalize I.fn .cot (e + f * t) = kn at *
  generalize hz1 : c + d * t = z1 at *
  field_simp
  subst hz1
  clear hn1 hb10
  grind


theorem rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors_holds_real : rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear


theorem rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors_holds_complex : rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_10Rule005LinearPowerTimesCscSquaredReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined
    Toolkit.complex_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear


def rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_05_10Rule008LinearTimesCscPowerReductionNondegenerate with
    id := "integration.rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)] }

theorem rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors.conditions
      rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors.body
      rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors.result rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors, rubi04_05_10Rule008LinearTimesCscPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬n = 0 := by grind
  have hg4 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.2.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb2.self_of_nhds
    ((hcs').const_mul _)).const_mul _).mul_const _).add
    ((((((hasDerivAt_id' t).const_mul _).const_add _).mul hc).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb2p.self_of_nhds
    ((hcs').const_mul _))).mul_const _)).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb20, K.pow_add_two _ hb20]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) n = V
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hg1 hg2 hg3 hg4 hb20 hb2c tri hs0
  grind


theorem rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors_holds_real : rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients


theorem rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors_holds_complex : rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_10Rule008LinearTimesCscPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients


def rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors : CalculusRule :=
  { rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate with
    id := "integration.rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors"
    conditions := [.ne (.app2 .mul (.pow (.var "f") (.int 2)) (.pow (.var "n") (.int 2))) (.int 0)] }

theorem rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors.conditions
      rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors.body
      rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors.result rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors, rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb3q := hb3.mono fun x h => K.defined_add_two h
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb3p := hb3.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬n = 0 := by grind
  have hg4 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.2.2.1, h])
  have hb3c := left_ne_zero_of_mul hb30
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1m.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb3.self_of_nhds
    ((hcs').const_mul _))).mul_const _).add ((((K.hasDerivAt_comp_div (f := fun v => c + d * v)
    hb1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _)).mul hc).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn UnaryOperation.csc (e + f * v)) hb3p.self_of_nhds
    ((hcs').const_mul _))).mul_const _)).add (h1.const_mul _)).add
    ((h2.const_mul _).neg)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb30, K.pow_add_two _ hb30, K.pow_add_neg_two _
    hb10]
  generalize P.pow (b * I.fn UnaryOperation.csc (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : c + d * t = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hn2 hg1 hg2 hg3 hg4 hb10 hb30 hb3c tri hs0
  grind


theorem rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors_holds_real : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients


theorem rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors_holds_complex : rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_10Rule009LinearPowerTimesCscPowerReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients


def rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests : CalculusRule :=
  { rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting with
    id := "integration.rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests"
    conditions := [] }

theorem rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests_holds_real : rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests.conditions
    rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests.body rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests.result
      rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests.integrals
  intro env hcs t hF
  simp [rubi04_05_10Rule010LinearPowerTimesCscPowerRewritingWithoutSelectionTests, rubi04_05_10Rule010LinearPowerTimesCscPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨h2, h1, hd⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (b * FieldInterpretation.real.sin (e + f * x)) n := hd.mono
    fun x h => by simpa using Section04.real_powDefined_mul_inv h
  refine ⟨⟨h2, hn, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h => ⟨⟨hn, h1, hd⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hn.self_of_nhds hd.self_of_nhds
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExtension.real.pow (b * FieldInterpretation.real.sin (e + f * t)) n = W at n1 ⊢
  field_simp


end OSR.Rubi
