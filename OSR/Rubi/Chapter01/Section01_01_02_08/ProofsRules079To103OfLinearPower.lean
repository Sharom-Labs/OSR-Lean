module

public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRules001To126
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.General
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate : CalculusRule := {rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion with
  id := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion.id ++ "Nondegenerate", conditions := [.gt (.var "p") (.int (0)), .int (.var "n"), .gt (.int (0)) (.var "n")] ++ [.ne (.var "c") (.int 0)]}

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "esimp" simpArgs (location)? : tactic
macro_rules
  | `(tactic| esimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "projectGuard" simpArgs "from" term : tactic
macro_rules
  | `(tactic| projectGuard [$xs,*] from $h) => `(tactic| simpa [$xs,*] using $h)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux  : ReductionHolds FieldInterpretation.real "x" rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.conditions rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.body rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.result rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.integrals := by
  intro env guards t source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3:ℝ)=some (3:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i4 : intValue? (4:ℝ)=some (4:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have nz : env "c" ≠ 0 := by
    have tmp := guards (rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.conditions[3]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  have pos : 0<env "p" := by
    have tmp := guards (rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.conditions[0]) (by exact List.getElem_mem ..)
    projectGuard [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Condition.Holds,Defined,eval,im,i2,i3,i4,FieldInterpretation.real] from tmp
  rcases hn : intValue? (env "n") with _|jn
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn] at hs
  have vn := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · have hs := source.self_of_nhds
    esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp] at hs
  have vp := (intValue?_eq_some_iff _ _).1 hp
  have sn : intValue? (env "n"+(1:ℝ))=some (jn+(1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vn];push_cast;ring)
  have sp : intValue? (env "p"+(-1:ℝ))=some (jp+(-1:ℤ)) := (intValue?_eq_some_iff _ _).2 (by rw [vp];push_cast;ring)
  have ppos : 0<jp := by exact_mod_cast (show (0:ℝ)<jp by rwa [←vp])
  constructor
  · intro j mem
    esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,List.mem_cons] at mem
    rcases mem with rfl|rfl <;> filter_upwards [source] with z h <;> esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp] at h ⊢
    all_goals grind
  · intro Φ slopes
    have h1 := slopes (rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.integrals[0]) (by exact List.getElem_mem ..)
    have h2 := slopes (rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.integrals[1]) (by exact List.getElem_mem ..)
    esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp] at h1 h2
    refine ⟨?_,?_⟩
    · filter_upwards with z
      esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp,assignmentWithIntegralValues,nz]
    · have h := (h1.const_mul (((env "a")*((env "c")⁻¹)))).add (h2.const_mul (((-1):ℝ)*((1:ℝ)*((env "c")⁻¹))))
      have hs := source.self_of_nhds
      esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp] at hs
      convert h using 1
      · funext z
        esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp,assignmentWithIntegralValues]
      · esimp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate,rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion,Defined,eval,im,i2,i3,i4,FieldInterpretation.real,hn,hp,sn,sp]
        rw [Toolkit.zpow_succ_eq_mul (env "c"+env "d"*t) jn (by grind)]
        rw [Toolkit.zpow_eq_zpow_add_neg_one_mul (env "a"+env "b"*t^2) jp ppos]
        generalize (env "c"+env "d"*t)^jn = Wn
        generalize (env "a"+env "b"*t^2)^(jp+ -1) = Wp
        field_simp [nz, (show t≠0 by grind)]
        ring

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real_integer_exponents : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.Holds .real := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #143: raising `p` by 1. -/
theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    ((((hasDerivAt_id' t).const_mul _).fun_neg).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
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

theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule081XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.1.2.8 #144: raising `n` by 1. -/
theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬n + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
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
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule082XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 1.1.2.8 #165: rewriting as the same integral. -/
theorem rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule103XPowerTimesLinearPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #141: lowering `p` by 1. -/
theorem rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body
        rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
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
  generalize hw1 : n + 2 * p + 1 = w1 at *
  generalize hw2 : n + 2 * p + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule079XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #150: splitting into two integrals. -/
theorem rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.conditions
      rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.body
        rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.result
      rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn2 := hcs
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * x ^ 2) 2 = 0 ∨ P.powDefined (I.root (a + b * x ^ 2) 2)
    (-1) := by
    filter_upwards [hba, hbb, hbc] with x hba hbb hbc
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb hbc h1 h2
  generalize I.root (a + b * t ^ 2) 2 = z1 at *
  generalize I.root (c + d * t) 2 = z2 at *
  field_simp
  grind

theorem rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule088LinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r155` with the condition `d ≠ 0`. -/
def rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion with
    id := rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.var "m") (.int 0),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p")] ++ [.ne (.var "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #155: splitting into two integrals. -/
theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.conditions
      rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.body
        rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.result
      rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, ho1, ho2, ho3, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho23n := oc.ne _ _ (oc.trans _ _ _ ho2 ho3)
  have ho3n := oc.ne _ _ ho3
  have ho31n := oc.ne _ _ (oc.trans _ _ _ ho3 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow t (m + (-1)) = P.pow t m / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (a + b * t ^ 2) p = W1 at *
  generalize P.pow t (m + (-1)) = W2 at *
  generalize P.pow t m = W3 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hz3 : c + d * t = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_real : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r157` with the condition `b ≠ 0`. -/
def rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 0),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #157: splitting into two integrals. -/
theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-2)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-2)) = P.pow (c + d * t) n / (c + d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-2)) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r158` with the condition `b ≠ 0`. -/
def rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .gt (.var "m") (.int 1),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #158: splitting into two integrals. -/
theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, hl1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + (-2)) = P.pow (e * t) m / (e * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (e * t) (m + (-2)) = W1 at *
  generalize P.pow (c + d * t) n = W2 at *
  generalize P.pow (e * t) m = W3 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi1128r159` with the condition `b ≠ 0`. -/
def rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .gt (.var "m") (.int 0),
    .gt (.int 1) (.var "m"),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.8 #159: splitting into two integrals. -/
theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, ho2, ho3, ho4, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho34n := oc.ne _ _ (oc.trans _ _ _ ho3 ho4)
  have ho4n := oc.ne _ _ ho4
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + (-1)) = P.pow (e * t) m / (e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (e * t) (m + (-1)) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1128r161` with the condition `a ≠ 0`. -/
def rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion with
    id := rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .nint (.var "m"),
    .nint (.var "n")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.8 #161: splitting into two integrals. -/
theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨ho1, hl1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (e * t) (m + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e * t) m = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : a + b * t ^ 2 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .real :=
  rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerPOfAPlusBTimesXSquared
  _root_.OSR.Toolkit.xPowerTimesPowerPOfAPlusBTimesXSquared _root_.OSR.Toolkit.variableTimesPowerMOfE _root_.OSR.Rubi.rubi01_01_02_08Rule052XPowerTimesQuadraticBinomialPowerOverLinearRewriting _root_.OSR.Rubi.rubi01_01_02_08Rule072XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting
  _root_.OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion _root_.OSR.Rubi.rubi01_01_02_08Rule106SqrtXOverProductOfLinearAndSqrtQuadraticBinomialExpansion
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #94: raising the exponent of `c + d x` and lowering that of `a + b x^2`. -/
theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.conditions rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.body
      rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.result rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, -, -, hc⟩ := hcs
  obtain ⟨⟨hL, hA⟩, hX⟩ := hF
  have ht := K.ne_zero_of_ne_zero_or_powDefined_neg_one hX.self_of_nhds
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hLi := hL.mono fun x hx => K.defined_add_one hx
  have hAi := hA.mono fun x hx => K.defined_add_neg_one hx
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  convert (h1.const_mul (a * c⁻¹)).add (h2.const_mul (-c⁻¹)) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_add_neg_one p hA0, K.pow_add_one n hL0]
  generalize P.pow (c + d * t) n = V
  generalize P.pow (a + b * t ^ 2) p = U
  generalize hzA : a + b * t ^ 2 = Az at hA0 ⊢
  field_simp
  rw [← hzA]
  ring

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_complex : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_real : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion_holds_real_integer_exponents : rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansion, rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule094LinearPowerTimesQuadraticBinomialPowerOverXExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_complex : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion_holds_real : rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansion, rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule093XPowerTimesQuadraticBinomialPowerOverLinearExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule095XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule096XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule097XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_complex : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion_holds_real : rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate) rfl []
    (by simp [rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansion, rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate]) (by simp)
    rubi01_01_02_08Rule099XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.body rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.result rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, ⟨k2, hi2⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : m = (k2 : 𝕜) + 1 / 2 := by linear_combination hi2
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination e * h)
  have hb1 : (e * x) ^ k2 = e ^ k2 * x ^ k2 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (e * x) 2 * (e ^ k2
      * x ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k1 H9 (by ring)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp2 := L.pow_eq_of_half_integer_exponent (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2) (r := I.root (c + d * x) 2
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) (k1 - 1) H9
      (by push_cast; ring) (by rw [hb2])
  have hz2 : e ^ (k2 + 1) = e ^ k2
      * e := zpow_eq_of_exponent_shift (n := k2) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := e) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := e ^ k2 * e) (k2 + 1) (H1)
      (by push_cast; ring) (hz2)
  have hz3 : x ^ (k2 + 1) = x ^ k2
      * x := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := x ^ k2 * x) (k2 + 1) (hn1)
      (by push_cast; ring) (hz3)
  have hp5 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn3 : I.root (e * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 = I.root (c + d * x) 2 * I.root (e
        * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨⟨⟨hr1, hr2⟩, hn3⟩, ⟨hp4.1, hp5.1⟩, H10⟩, hp3.1, ?_⟩
  have hx1 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))
  have hx2 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ hr2
  generalize I.root (e * x) 2 = X1 at *
  generalize e ^ k2 = X2 at *
  generalize x ^ k2 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  generalize (c + d * x) ^ k1 = X5 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : c = -(d * x) + X4 ^ 2 := by linear_combination -hs2
  generalize eD1 : a + b * x ^ 2 = D1 at *
  generalize eD2 : (-(d * x) + X4 ^ 2) + d * x = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_real : rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_complex : rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting.HoldsForAllExponents .complex := rubi01_01_02_08Rule098XPowerTimesLinearPowerOverQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.conditions rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.body rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.result rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 := L.root_of_half _ _ (k1 + 1) H7 (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  have hb1 : (e * x) ^ k1 = e ^ k1 * x ^ k1 := by
    rw [show e * x = e * x by ring, mul_zpow]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := e * x) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (e * x) 2 * (e ^ k1
      * x ^ k1)) k1 H7
      (by ring) (by rw [hb1])
  have hz1 : e ^ (k1 + 1) = e ^ k1
      * e := zpow_eq_of_exponent_shift (n := k1) H1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := e ^ k1 * e) (k1 + 1) (H1)
      (by push_cast; ring) (hz1)
  have hz2 : x ^ (k1 + 1) = x ^ k1
      * x := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := x ^ k1 * x) (k1 + 1) (hn1)
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2]
  have hn3 : I.root (c + d * x) 2 ≠ 0 := fun h => H9 (by linear_combination (a + b * x ^ 2) * h)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 = I.root (c + d * x) 2 * I.root (e
        * x) 2 by ring]
    exact mul_ne_zero (hn3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  have hn5 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn6 : a + b * x ^ 2 ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨hr1, H8⟩, hn4⟩, hp3.1, hn6⟩, hp2.1, ?_⟩
  have hx1 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hs1 := L.root_sq _ hr1
  generalize I.root (e * x) 2 = X1 at *
  generalize e ^ k1 = X2 at *
  generalize x ^ k1 = X3 at *
  generalize I.root (c + d * x) 2 = X4 at *
  have hd_hs1 : x ≠ 0 := by simp only [ne_eq, not_false_eq_true, *]
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : a + b * x ^ 2 = D1 at *
  field_simp

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_real : rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.HoldsForAllExponents .real := rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_complex : rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting.HoldsForAllExponents .complex := rubi01_01_02_08Rule102XPowerOverProductOfSqrtLinearAndQuadraticBinomialRewriting_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.1.2.8 #162, with b c^2 + a d^2 ≠ 0. -/
def rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:162"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "c")) (.var "d")) (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "x")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  independent := ["e", "m", "c", "d", "n", "a", "b"]
  conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 0),
    .nint (.var "m"),
    .nint (.var "n"),
    .ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)]
  priority := 200796
  description := "RUBI 1.1.2.8 #162"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:162" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#162"

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨-, Hg1, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := e * x) (e := m + -1 * 1) (r := P.pow (e * x) m * (e
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp1.1, H8⟩, ⟨hp1.1, hp2.1⟩, H9⟩, ⟨H6, H6⟩, ?_⟩
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by linear_combination e * h)
  generalize P.pow (e * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c ^ 2 + a * d ^ 2 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_01_02_08Rule100XPowerTimesLinearPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 1.1.2.8 #163, with -a b^(-1) ≥ 0. -/
def rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:163"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.var "x"))) (.int (-1))))),
    ("I2", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "e") (.var "x")) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2)) (.app2 .mul (.int (-1)) (.var "x")))) (.int (-1)))))]
  independent := ["e", "c", "d", "a", "b"]
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 0)]
  priority := 200797
  description := "RUBI 1.1.2.8 #163"
  provenance := migratedListProvenance "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:163" "1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p.m#163"

theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.conditions rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.body rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.result rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, Hg1⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H3
  have hr2 : e * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := 0) (b := e) (f := fun y => e * y)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hq_1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp
  have hn1 : x + I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x - I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn2 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a
        * b⁻¹) 2 + x) = I.root (c + d * x) 2 * I.root (e * x) 2 * (x + I.root (-1 * a
        * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hr1)) ((L.root_ne_zero H7 hr2))) (hn1)
  have hn3 : x - I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x + I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) = (-1)
        * I.root (c + d * x) 2 * I.root (e * x) 2 * (x - I.root (-1 * a * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero H8 hr1))) ((L.root_ne_zero H7 hr2))) (hn3)
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H5, (L.rootDefined_of_nonneg _ Hg1)⟩, hn2⟩, ⟨⟨H7, H8⟩, H5,
      (L.rootDefined_of_nonneg _ Hg1)⟩, hn4⟩, ⟨mul_ne_zero (by norm_num) (H5),
      mul_ne_zero (by norm_num) (H5)⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * b⁻¹) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (inv_ne_zero (H5))))
  have hn5 : x ≠ 0 := fun h => hr2 (by linear_combination e * h)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H8 hr1)
  have hx3 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hn6 : I.root (-1 * a * b⁻¹) 2 + x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : I.root (-1 * a * b⁻¹) 2 + -1 * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn9 : a + b * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hd1 : x ≠ 0 := hn5
  have hs2 := L.root_sq _ H8
  have hs3 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)]; field_simp
  generalize I.root (e * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (-1 * a * b⁻¹) 2 = X3 at *
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H1).1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : a = -(b * X3 ^ 2) := by linear_combination hs3
  generalize eD1 : X3 + x = D1 at *
  generalize eD2 : X3 + -1 * x = D2 at *
  generalize eD3 : (-(b * X3 ^ 2)) + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real := rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex := rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionNondegenerate_holds_of_laws InterpretationLawsNearPoint.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Ho1, Hg1, -, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 2 * b * (p + 1) ≠ 0 := by
    rw [show 2 * b * (p + 1) = 2 * b * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H4)) (hn1)
  refine ⟨⟨hp4.1, hp1.1⟩, ⟨⟨⟨H5, hp1.1⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule080XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.conditions rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.body rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.result rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨hp2.1, H6⟩, ⟨⟨H5, mul_ne_zero (H4) ((L.root_of_pos _ Hg1).2)⟩, H4⟩, ?_⟩
  have hx1 : n ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c + d * x) n = X1 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_real : rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_complex : rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule083XTimesLinearPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨Hg1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨hp4.1, H8⟩, ⟨⟨⟨H7, hp1.1⟩, mul_ne_zero (H5) (H1)⟩, mul_ne_zero (H5) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (a + b * x ^ 2) p = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : n + 2 * p + 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule084XTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Ho1, H1, ⟨k2, hi1⟩, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : p = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb1 : (c + d * x) ^ (k1 - 1) = (c + d * x) ^ k1 * (c + d * x)⁻¹ := hz1
  have hp2 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n + -1 * 1) (r := P.pow (c + d * x) n
      * ((c + d * x) ^ k1 * (c + d * x)⁻¹)) 1 (k1 - 1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (a + b
      * x ^ 2) ((k2 : 𝕜) / 2) * (a + b * x ^ 2)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1
      * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜) + -1 * 1) (r := d ^ k1 * d⁻¹) (k1 - 1) (H3)
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H3)
      (by ring) (rfl)
  have hz3 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d
      * x) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H9) 1 (-2) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hb2 : (c + d * x) ^ (k1 - 2) = (c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹ := hz3
  have hp6 := L.shift (v := c + d * x) (e := (k1 : 𝕜) + n + -1 * 1 + -1) (r := P.pow (c + d
      * x) n * ((c + d * x) ^ k1 * ((c + d * x) ^ 2)⁻¹)) 1 (k1 - 2) H9 rfl
      (by push_cast; ring) (by rw [hb2]; simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := a + b * x ^ 2) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (a + b
      * x ^ 2) ((k2 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H9))
      (by ring) (rfl)
  have hp9 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜) + -1 * 2) (r := (c + d * x) ^ k1
      * ((c + d * x) ^ 2)⁻¹) (k1 - 2) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (hz3)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2]
  refine ⟨⟨⟨H9, H10⟩, ⟨⟨hp5.1, hp1.1⟩, hp8.1⟩, hp9.1⟩, ⟨⟨⟨hp2.1, hp3.1⟩, hp4.1,
      mul_ne_zero (mul_ne_zero (H6) (mul_ne_zero ((zpow_ne_zero k1 H3)) (inv_ne_zero (H3)))) (H1)⟩,
      hp5.1, mul_ne_zero (mul_ne_zero (H6) ((zpow_ne_zero k1 H3))) (H1)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H3)
  have hx2 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  generalize P.pow (a + b * x ^ 2) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize x ^ k1 = X3 at *
  generalize (c + d * x) ^ k1 = X4 at *
  generalize d ^ k1 = X5 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + n + 2 * ((k2 : 𝕜) / 2) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := rubi01_01_02_08Rule092XPowerTimesLinearPowerTimesQuadraticBinomialPowerReduction_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
