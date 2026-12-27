module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # The monomial change of variable in a binomial power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem monomial_substitution_of_jacobian {cs : List Condition} (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P)
    (jacobian : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      ∀ t, P.powDefined t (env "n") → env "n" ≠ 0 ∧
        P.powDefined (P.pow t (env "n")) ((env "n")⁻¹ + (-1)) ∧
        P.pow (P.pow t (env "n")) ((env "n")⁻¹ + (-1)) = t * (P.pow t (env "n"))⁻¹) :
    SubstitutionHoldsForAllExponents I P "x" cs
      rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.body rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.result
      rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.integrals rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  have hJ := jacobian env hcs t (by simpa only [rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution] using hF.1.self_of_nhds)
  clear hcs jacobian
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hrt⟩ := hJ
  have ht0 := K.ne_zero _ _ hba.self_of_nhds
  have hrt0 := al.ne_zero _ _ hba.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined x (n⁻¹ + (-1)) :=
    K.defined_nhds _ _ hrt.1
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * x) p :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbb.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hrt.2]
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hba hbb h1
  generalize P.pow (a + b * P.pow t n) p = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp

def rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal : CalculusRule := { rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:2"
  conditions := [.int (.pow (.var "n") (.int (-1)))] }

theorem rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal.conditions
      rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal.body rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal.result rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal.integrals rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal.substs := by
  refine monomial_substitution_of_jacobian I P K A fun env hc t ht => ?_
  have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, evalWithPowers, K.pow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at h
  have hn := K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa only [DefinedWithPowers, evalWithPowers, Int.cast_neg, Int.cast_one, Expr.closed, toInt?_neg_one, Option.some.injEq, exists_eq_left', neg_lt_zero, zero_lt_one, true_implies, true_and] using h.1)
  exact ⟨hn, A.defined_and_pow_pow_inv_sub_one K ht hn h.2 rfl⟩

theorem rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal_holds_real : rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal.HoldsForAllExponents .real :=
  rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal_holds_complex : rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionIntegerReciprocal_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex

def rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionRealJacobian : CalculusRule := { rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitution with
  id := "integration.rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionRealJacobian"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:2"
  conditions := [.or (.int (.pow (.var "n") (.int (-1)))) (.nint (.var "n"))] }

theorem rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionRealJacobian_holds_real : rubi01_01_03_01Version4_16Rule002BinomialPowerSubstitutionRealJacobian.HoldsForAllExponents .real := by
  refine monomial_substitution_of_jacobian FieldInterpretation.real PowerExtension.real
    PowerDerivativeLaws.real PowerAlgebraLaws.real fun env hc t ht => ?_
  have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
  simp only [ConditionHoldsWithPowers, evalWithPowers, PowerDerivativeLaws.real.pow_neg_one, Int.cast_neg, Int.cast_one, Int.cast_zero] at h
  rcases h with h | h
  · have hn := PowerDerivativeLaws.real.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa only [DefinedWithPowers, evalWithPowers, Int.cast_neg, Int.cast_one, Expr.closed, toInt?_neg_one, Option.some.injEq, exists_eq_left', neg_lt_zero, zero_lt_one, true_implies, true_and] using h.1)
    exact ⟨hn, PowerAlgebraLaws.real.defined_and_pow_pow_inv_sub_one PowerDerivativeLaws.real ht hn h.2 rfl⟩
  · have hn : env "n" ≠ 0 := fun h0 =>
      h.2 ⟨0, (FieldInterpretation.real.toInt?_eq _ _).2 (by simpa using h0)⟩
    refine ⟨hn, ?_⟩
    obtain htPos := ht.resolve_right fun hi => by
      obtain ⟨k, hk⟩ := hi.2
      exact h.2 ⟨k, (FieldInterpretation.real.toInt?_eq _ _).2 hk⟩
    change 0 < t at htPos
    refine ⟨.inl (Real.rpow_pos_of_pos htPos _), ?_⟩
    change (t ^ env "n") ^ ((env "n")⁻¹ + (-1 : ℝ)) = t * (t ^ env "n")⁻¹
    rw [← Real.rpow_mul htPos.le, mul_add, mul_inv_cancel₀ hn, Real.rpow_add htPos, Real.rpow_one,
      mul_neg_one, Real.rpow_neg htPos.le]

end OSR.Rubi
