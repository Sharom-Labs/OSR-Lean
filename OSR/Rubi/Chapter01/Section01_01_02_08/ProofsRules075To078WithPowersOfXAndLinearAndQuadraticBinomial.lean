module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules062To085WithPowersOfLinearAndXAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_02_08.ProofsAtExponentMinusOne -- shake: keep (export discovers the refutations here)
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules039To061WithPowersOfLinear
import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules087To106WithPowersOfLinearAndQuadraticBinomial
import OSR.Toolkit.BinomialConditions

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

theorem rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.conditions rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.body rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.result rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.integrals := by
  intro env guards t source
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have guard : ((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))≠0 := by
    have h := guards (rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.conditions[0]) (by exact List.getElem_mem ..)
    simpa [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion,Condition.Holds,Defined,eval,i2] using h
  try simp at guard
  constructor
  · intro i mem
    simplifyExpr [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> simplifyExpr [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h ⊢ <;> tauto
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.integrals[1]) (by exact List.getElem_mem ..)
    simplifyExpr [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      simplifyExpr [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues,guard]
    · have h := ((h1.const_mul ((((-1):K)*env "c"*env "d"*(((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))⁻¹)))).add (h2.const_mul (((1:K)*(((env "b"*(env "c"^2))+(env "a"*(env "d"^2)))⁻¹)))))
      have source0 := source.self_of_nhds
      simplifyExpr [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2] at source0
      obtain ⟨ha,hb⟩ := source0
      convert h using 1
      · funext z
        simplifyExpr [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2,assignmentWithIntegralValues]
      · simplifyExpr [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion,Toolkit.bTimesCMinusATimesDNonzeroCondition,Defined,eval,im,i2]
        generalize eqA : env "c" + env "d"*t = A at ha ⊢
        generalize eqB : env "a" + env "b"*t^2 = B at hb ⊢
        generalize eqD : env "b"*env "c"^2+env "a"*env "d"^2 = D at guard ⊢
        field_simp [ha,hb,guard]
        subst A B D
        ring

theorem rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.Holds .real := rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

theorem rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.Holds .complex := rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws_integer_exponents _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #139: raising `n` by 2 and lowering `p` by 1. -/
theorem rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hk2, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬n + 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (n + 2) = P.pow (c + d * t) n * (c + d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (c + d * t) (n + 2) = W3 at *
  generalize P.pow (a + b * t ^ 2) p = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  generalize hw3 : n + 2 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule077XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r138` with the condition `p + 1 ≠ 0`. -/
def rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 3)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)] ++ [.ne (.app2 .add (.var "p") (.int
      1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #138: raising `n` by 1. -/
theorem rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : b * c ^ 2 + a * d ^ 2 = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule076XTimesLinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #140: raising `n` by 1 and lowering `p` by 1. -/
theorem rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 2 * p + 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule078XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #75: partial fractions. -/
theorem rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.conditions rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.body
      rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.result rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hz : ∀ᶠ x in 𝓝 t, c + d * x ≠ 0 ∧ a + b * x ^ 2 ≠ 0 :=
    hF.mono fun x h => h.elim id fun h => mul_ne_zero_iff.1 (K.ne_zero _ _ h)
  obtain ⟨hC0, hA0⟩ := hz.self_of_nhds
  refine ⟨⟨hz.mono fun x h => Or.inl h.1, hz.mono fun x h => Or.inl h.2⟩,
    fun Φ h1 h2 => ⟨Or.inl hcs, ?_⟩⟩
  convert (h1.const_mul (-(c * d * (b * c ^ 2 + a * d ^ 2)⁻¹))).add
    (h2.const_mul (b * c ^ 2 + a * d ^ 2)⁻¹) using 1
  · funext v; simp only [Pi.add_apply]; ring
  generalize hs : b * c ^ 2 + a * d ^ 2 = s at hcs ⊢
  generalize hzC : c + d * t = C at hC0 ⊢
  generalize hzA : a + b * t ^ 2 = A at hA0 ⊢
  field_simp
  rw [← hs, ← hzC, ← hzA]
  ring

theorem rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_08Rule075XOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi
