module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.RealLinePowerLaws
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_01.Lemmas.PowerLaws

@[expose] public noncomputable section

/-! # Exact written powers and divisors for monomial rules -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor : CalculusRule := { rubi01_01_01_01Rule025XPowerClosedForm with
  id := "integration.rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:25"
  conditions := [.ne (.app2 .add (.var "p") (.int (-1))) (.int 0)] }

theorem rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.conditions rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.body rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor, rubi01_01_01_01Rule025XPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "p" = p at *
  have hp : p + -1 ≠ 0 := hcs
  obtain ⟨hx, hA⟩ := hF
  simp only [K.pow_neg_one] at *
  have ht : t ≠ 0 := by
    have := K.ne_zero _ _ hA.self_of_nhds
    exact fun h => this (by simp [h])
  refine ⟨⟨⟨hx, hA.mono fun v hv => K.defined_add_neg_one hv⟩, Or.inl hp⟩, ?_⟩
  have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  convert ((K.hasDerivAt_comp_div (f := fun v => a * v⁻¹) (K.defined_add_neg_one hA0)
    ((hasDerivAt_inv ht).const_mul a)).const_mul (-a)).mul_const ((p + -1)⁻¹) using 1
  · funext v; ring
  rw [K.pow_add_neg_one p hu]
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  field_simp

theorem rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor_holds_real : rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor_holds_complex : rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor_instance_real :
    let env : String → ℝ := fun k => if k = "p" then 2 else 1
    (∀ c ∈ rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.body := by
  norm_num [rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor, rubi01_01_01_01Rule025XPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one]

theorem rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor_instance_complex :
    let env : String → ℂ := fun k => if k = "p" then 2 else 1
    (∀ c ∈ rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor.body := by
  norm_num [rubi01_01_01_01Rule025XPowerClosedFormAtWrittenDivisor, rubi01_01_01_01Rule025XPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one]

def rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift : CalculusRule := { rubi01_01_01_01Rule028TwoXPowersRewriting with
  id := "integration.rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.1 (a+b x)^m.m:28"
  conditions := [.int (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1))))] }

theorem rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (L : Toolkit.PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.conditions rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.body rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.result
      rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.integrals := by
  intro env hcs t hF
  have hc := hcs (.int (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))))
    (by simp [rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift, rubi01_01_01_01Rule028TwoXPowersRewriting])
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedWithPowers, evalWithPowers] at hd hk
  simp [rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift, rubi01_01_01_01Rule028TwoXPowersRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hak := zpow_ne_zero k ha
  rw [hk]
  refine ⟨⟨hN, Or.inl hn, hA.mono fun v hv => K.shift_defined _ _ k hv⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, K.int_defined a k ha⟩, Or.inl (by rw [K.pow_int]; exact hak)⟩, ?_⟩⟩
  convert hΦ.const_mul ((P.pow a k)⁻¹) using 1
  have hm : P.pow t m = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← hk]
    congr 1; field_simp
  rw [K.pow_int, K.pow_add_int _ _ _ hu, mul_zpow, hm]
  field_simp

theorem rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift_holds_real : rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift_holds_complex : rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

theorem rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift_instance_real :
    let env : String → ℝ := fun k => if k = "n" then 1 else 2
    (∀ c ∈ rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.body := by
  norm_num [rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift, rubi01_01_01_01Rule028TwoXPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one]

theorem rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift_instance_complex :
    let env : String → ℂ := fun k => if k = "n" then 1 else 2
    (∀ c ∈ rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift.body := by
  norm_num [rubi01_01_01_01Rule028TwoXPowersRewritingAtEveryIntegralShift, rubi01_01_01_01Rule028TwoXPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one]

end OSR.Rubi
