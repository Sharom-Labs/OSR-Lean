module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public noncomputable section

/-! # Binomial-power raising with a matched monomial order -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors : CalculusRule := { rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy with
  id := "integration.rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:13"
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors.conditions
      rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors.body rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors.result
      rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_real : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors_instance_real :
    let r := rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "m" then 0 else if s = "p" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_complex : rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex

theorem rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors_instance_complex :
    let r := rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "m" then 0 else if s = "p" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopyWithWrittenDivisors, rubi04_01_11Rule013XPowerTimesBinomialPowerTimesSinReductionListCopy, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

def rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors : CalculusRule := { rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction with
  id := "integration.rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.11 (e x)^m (a+b x^n)^p sin:14"
  conditions := [.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .or (.int (.var "n")) (.gt (.var "e") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)] }

theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.conditions
      rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.body rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.result
      rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨he1, hio1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hb3.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (n + (-1)) :=
    hb2.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, n + (-1) = k) ∨ I.lt 0 e :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (-1), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base e t (n + (-1)) hmi hb1.self_of_nhds hd2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).const_mul _).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb30 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (n + (-1)) = P.pow t n / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb20 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb20)).symm
  simp only [hp1, hp2]
  clear hb1 hb2 hb3 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow e (n + (-1)) = W3 at *
  generalize P.pow t (n + (-1)) = W4 at *
  have hsc4 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn1 at *
  generalize I.cos (c + d * t) = cs1 at *
  generalize P.pow t n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hz3 : a + b * W5 = z3 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_real : rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real

theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors
    let env : String → ℝ := fun s => if s = "m" then 0 else if s = "p" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c) ∧
      DefinedWithPowers FieldInterpretation.real PowerExtension.real env r.body := by
  norm_num [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]

theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_complex : rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex PowerAlgebraLaws.complex

theorem rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors
    let env : String → ℂ := fun s => if s = "m" then 0 else if s = "p" then 1 / 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex env r.body := by
  norm_num [rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReductionWithWrittenDivisors, rubi04_01_11Rule014XPowerTimesBinomialPowerTimesCosReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, intValue?_eq_some_iff]

end OSR.Rubi
