module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.1.3 #38: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated.body rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated.result
      rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule038LinearPowerTimesLinearOverQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.2.1.3 #39: rewriting as the same integral. -/
theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated.conditions
      rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated.body rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated.result
      rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_real : rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_complex : rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule039LinearPowerTimesLinearOverQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.1.3 #42: lowering `m` by 1 and raising `p` by 1. -/
theorem rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction.conditions
      rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction.body rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction.result
      rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, he1, hl1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + (-1)) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_real : rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule042LinearPowerTimesLinearTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1213r40` with the condition `p + 1 ≠ 0`. -/
def rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g")))) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))))) (.int 0)] ++ [.ne (.app2 .add (.var "p")
      (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.3 #40: closed form. -/
theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.body
        rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, he1, he2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 2).const_mul _)))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a + b * t + c * t ^ 2) (p + 1) = P.pow (a + b * t + c * t ^ 2) p *
    (a + b * t + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (a + b * t + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t + c * t ^ 2) p = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + b * t + c * t ^ 2 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1213r41` with the condition `p + 1 ≠ 0`. -/
def rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate : CalculusRule :=
  { rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.var "f")) (.app2 .mul (.app2 .mul (.var "a") (.var "e")) (.var "g"))) (.int 0)] ++ [.ne (.app2 .add (.var "p")
      (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.1.3 #41: closed form. -/
theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions
      rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.body
        rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, he2, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 2) (p + 1) = P.pow (a + c * t ^ 2) p * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (d + e * t) (m + 1) = W2 at *
  generalize P.pow (a + c * t ^ 2) p = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : a + c * t ^ 2 = z2 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real : rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! ## Refutations at exponent minus one -/

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.FractionalPower.RealCounterexample Filter Topology

local macro "complex_result_domain" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    assignmentWithIntegralValues])

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm_not_holds_real :
    ¬ rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "m" then -1 else if s = "d" then 2 else if s = "a" then 3 else if s = "b" then 2 else if s = "f" then -1 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℝ) ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 3 + 2 * v + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 3 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + v :=
      (show ContinuousAt (fun v : ℝ => 2 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, hQ, hL, hQ.ne', hL.ne']
  · real_defined [r, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm_not_holds_complex :
    ¬ rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "m" then -1 else if s = "d" then 2 else if s = "a" then 3 else if s = "b" then 2 else if s = "f" then -1 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℂ) ?_ ?_ ?_
  · complex_result_domain [r, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 3 + 2 * v + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 3 + 2 * v + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 2 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_result_domain [r, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · complex_result_domain [r, rubi01_02_01_03Version4_16Rule040LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_not_holds_real :
    ¬ rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm
  let env : String → ℝ := fun s => if s = "p" then -1 else if s = "m" then -1 else if s = "a" then 2 else if s = "f" then -2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℝ) ?_ ?_ ?_
  · real_defined [r, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 1, 0 < 2 + v ^ 2 :=
      (show ContinuousAt (fun v : ℝ => 2 + v ^ 2) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    have hL : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
      (show ContinuousAt (fun v : ℝ => 1 + v) 1 by fun_prop).eventually
        (lt_mem_nhds (by norm_num))
    filter_upwards [hQ, hL] with v hQ hL
    real_defined [r, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, hQ, hL, hQ.ne', hL.ne']
  · real_defined [r, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env]

/-- The literal term is undefined at `1` with `p = -1`, although the source is regular. -/
theorem rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm_not_holds_complex :
    ¬ rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm
  let env : String → ℂ := fun s => if s = "p" then -1 else if s = "m" then -1 else if s = "a" then 2 else if s = "f" then -2 else 1
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (1 : ℂ) ?_ ?_ ?_
  · complex_result_domain [r, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env]
  · have hQ : ∀ᶠ v : ℂ in 𝓝 1, 2 + v ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 2 + v ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    have hL : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + v) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hQ, hL] with v hQ hL
    complex_result_domain [r, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env, hQ, hL, Complex.slitPlane_ne_zero hQ, Complex.slitPlane_ne_zero hL]
  · complex_result_domain [r, rubi01_02_01_03Version4_16Rule041LinearPowerTimesLinearTimesQuadraticBinomialPowerClosedForm, env]

end

end OSR.Rubi
