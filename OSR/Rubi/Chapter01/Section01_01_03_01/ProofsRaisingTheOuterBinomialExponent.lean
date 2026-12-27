module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Raising the outer binomial exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator : CalculusRule := { rubi01_01_03_01Rule041BinomialPowerReduction with
  id := "integration.rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:4"
  conditions := [.ne (.var "n") (.int 0), .ne (.var "a") (.int 0), .ne (.var "p") (.int (-1))] }

theorem rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator.conditions
      rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator.body
        rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator.result
      rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator, rubi01_01_03_01Rule041BinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn3, hn4⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow x n) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := fun h => hn4 (by linear_combination h)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * P.pow t n) (p + 1) = P.pow (a + b * P.pow t n) p * (a + b * P.pow t n)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (a + b * P.pow t n) (p + 1) = W1 at *
  generalize P.pow (a + b * P.pow t n) p = W2 at *
  generalize P.pow t n = W3 at *
  generalize hz2 : a + b * W3 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator_holds_real : rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator.HoldsForAllExponents .real :=
  rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator_holds_complex : rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_03_01Rule041BinomialPowerReductionNonzeroDenominator_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi
