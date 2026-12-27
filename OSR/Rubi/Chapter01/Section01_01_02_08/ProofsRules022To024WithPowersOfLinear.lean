module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To022WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules023To038WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.body rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  constructor
  · intro i mem
    simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues]
    · have h := ((h1.const_mul (env "c")).add (h2.const_mul (env "d")))
      have source0 := source.self_of_nhds
      simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at source0
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2]
        field_simp [*]

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.Holds .real := rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.Holds .complex := rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #92: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hk2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hg2 : ¬m + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => v) hd3.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule022XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r94` with the condition `a ≠ 0`. -/
def rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "p") (.int (-1)),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #94: raising `m` by 1. -/
theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, ho1, hi2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #23: the numerator `c + d x` is distributed next to a square root. -/
theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.body
      rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.result rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hR, hD⟩ := hF
  have hz : ∀ᶠ x in 𝓝 t, x ≠ 0 ∧ I.root (a + b * x ^ 2) 2 ≠ 0 :=
    hD.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨ht, hR0⟩ := hz.self_of_nhds
  refine ⟨⟨⟨hR, hD⟩, hR, hz.mono fun x h => Or.inl h.2⟩, fun Φ h1 h2 => ?_⟩
  convert (h1.const_mul c).add (h2.const_mul d) using 1
  field_simp

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule023LinearOverProductOfXAndSqrtQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReduction, rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_08Rule024XPowerTimesLinearTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real
