module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02.Lemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.BinomialPowerRecurrences
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.QuadraticBinomialReductionCopies
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "reduceSlope" simpArgs : tactic
macro_rules
  | `(tactic| reduceSlope [$xs,*]) => `(tactic| simp only [Pi.mul_apply, Pi.inv_apply, Function.comp_apply, $xs,*])

theorem Section01_01_02_02.hasDerivAt_x_power_mul_quadratic_power_lowering_reduction (a b t : ℝ) (j k : ℤ) (pos : 0<j) (ht : t≠0) (hk : k+1≠0)
    (F : ℝ → ℝ) (s : HasDerivAt F (t^(k+2)*(a+b*t^2)^(j-1)) t) :
    HasDerivAt (fun z => z^(k+1)*(a+b*z^2)^j*((k:ℝ)+1)⁻¹ +
      (-1)*(2*b*(j:ℝ)*((k:ℝ)+1)⁻¹*F z)) (t^k*(a+b*t^2)^j) t := by
  have P := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t (Toolkit.hasDerivAt_quadratic_binomial a b t)
  have X := hasDerivAt_zpow (k+1) t (Or.inl ht)
  apply (((X.mul P).mul_const ((k:ℝ)+1)⁻¹).add
    ((s.const_mul (2*b*(j:ℝ)*((k:ℝ)+1)⁻¹)).const_mul (-1))).congr_deriv
  have den : (k:ℝ)+1≠0 := by exact_mod_cast hk
  reduceSlope [Int.cast_add,Int.cast_one,Int.add_sub_cancel]
  rw [show t^(k+2)=t^(k+1)*t by rw [← zpow_add_one₀ ht]; congr 1; omega]
  field_simp [den]
  ring

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction_holds_real_integer_exponents : rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.Holds .real := by
  intro env gs t source
  have two : intValue? (2:ℝ)=some 2 := by simpa using Toolkit.intValue_real_intCast 2
  have neg : intValue? (-1:ℝ)=some (-1) := by simpa using Toolkit.intValue_real_intCast (-1)
  have st := source.self_of_nhds
  rcases hp : intValue? (env "p") with _ | j
  · project [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp] at st
  have pj := (intValue?_eq_some_iff _ _).1 hp
  rcases hm : intValue? (env "m") with _ | k
  · project [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Defined,eval,FieldInterpretation.real,two,hp,hm] at st
  have mk := (intValue?_eq_some_iff _ _).1 hm
  have k1 : intValue? (env "m"+1)=some (k+1) := (intValue?_eq_some_iff ..).2 (by rw [mk];push_cast;ring)
  have k2 : intValue? (env "m"+2)=some (k+2) := (intValue?_eq_some_iff ..).2 (by rw [mk];push_cast;ring)
  have pos := gs rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,neg] at pos
  have jp : 0<j := by rw [pj] at pos;exact_mod_cast pos
  have step : intValue? (env "p"+ -1)=some (j-1) := (intValue?_eq_some_iff ..).2 (by rw [pj];push_cast;ring)
  have j0 : ¬j<0 := by omega
  have j1 : ¬j-1<0 := by omega
  have res := gs rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,neg] at res
  have less : env "m"+1<0 := by linarith
  have denom := less.ne
  have kn : k<0 := by exact_mod_cast (show (k:ℝ)<0 by linarith)
  have kn1 : k+1≠0 := by exact_mod_cast (show (k:ℝ)+1≠0 by linarith)
  constructor
  · intro i hi
    have eq : i = ("I1",rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.integrals[0].2) := List.mem_singleton.mp hi
    subst i
    filter_upwards [source] with v hv
    project [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at hv ⊢
    grind
  · intro Φ slopes
    have sl := slopes rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.integrals[0] (by exact List.getElem_mem ..)
    project [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at sl
    constructor
    · filter_upwards [source] with v hv
      project [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at hv ⊢
      grind
    · project [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,two,neg,hp,hm,k1,k2,step,j0,j1,denom,kn] at st ⊢
      have der := Section01_01_02_02.hasDerivAt_x_power_mul_quadratic_power_lowering_reduction (env "a") (env "b") t j k jp st kn1 (Φ "I1") sl
      simpa [pj,mk] using der

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #33: lowering `p` by 1. -/
def rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:33"
  conditions := [.ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions
      rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result
      rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hbb.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + (-1)) = P.pow (a + b * t ^ 2) p / (a + b * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction.conditions
      rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction.body rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction.result
      rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions]))
    (rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws I P K)

theorem rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule032XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1122r36` with the condition `a ≠ 0`. -/
def rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #36: raising `p` by 1. -/
def rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:36"
  conditions := [.ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions
      rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body
        rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result
      rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hg2, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c * t) (m + 1) = P.pow (c * t) m * (c * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow (c * t) (m + 1) = W3 at *
  generalize P.pow (c * t) m = W4 at *
  have hba_c : c ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have hp := (hs (.gt (.int (-1)) (.var "p")) (by simp [rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate])).2.2
      have hn := (ord.2 (env "p") (by simpa [evalWithPowers] using hp)).2.1
      simp [rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hn]
      simpa [evalWithPowers] using (hs (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate])).2.2)
    (rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws I P K)

theorem rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real
  :=
  rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_01Rule009QuadraticBinomialPowerReductionCopy _root_.OSR.Rubi.rubi01_01_02_02Rule002XTimesQuadraticBinomialPowerClosedForm _root_.OSR.Rubi.rubi01_01_02_02Rule003XPowerTimesQuadraticBinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_01_02_03Rule020QuadraticBinomialPowerTimesQuadraticBinomialReductionCopy
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #30: lowering the exponent of `a + b x^2`. -/
def rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction with
  id := "integration.rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p.m:30"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body
      rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hm : m + 1 ≠ 0 := hcs
  obtain ⟨hX, hA⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  refine ⟨⟨hX.mono fun x h => K.defined_add_two h, hA.mono fun x h => K.defined_add_neg_one h⟩,
    fun Φ h1 => ⟨⟨⟨hXi, hA⟩, Or.inl hm⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_pow_div hXi.self_of_nhds).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hA.self_of_nhds)).mul_const _).add (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hX0, K.pow_add_two _ hX0, K.pow_add_neg_one p hA0]
  field_simp
  ring

theorem rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (signs : ∀ p : 𝕜, (I.lt 0 p → p ≠ 0 ∧ 2 * p + 1 ≠ 0 ∧ 4 * p + 1 ≠ 0) ∧
      (I.lt p (-1) → p + 1 ≠ 0)) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.conditions rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.body
      rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.result rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have he := hs (.eq (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int (2)) (.int (-1)))) (.var "p")) (.int 0)) (by simp [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction])
      have hp := (hs (.gt (.var "p") (.int 0)) (by simp [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction])).2.2
      have hp0 := ((signs (env "p")).1 (by simpa [evalWithPowers] using hp)).1
      have hmp := he.2.2
      simp [evalWithPowers, K.pow_neg_one] at hmp
      have hm : env "m" + 1 ≠ 0 := fun h => hp0 (by linear_combination hmp - h / 2)
      simpa [rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hm)
    (rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws I P K)

theorem rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_02.real_exponent_ne_zero_of_order_condition

theorem rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule030XPowerTimesQuadraticBinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_ne_of_pos_and_ne_of_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:37"
  conditions := [.ne (.app2 .add (.var "m") (.int (-1))) (.int 0),
    .ne (.var "b") (.int 0)] }

theorem rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hm, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := m + -1 * 1 + -1) (r := P.pow x m * (x ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + -1 * 2) (r := P.pow x m * (x ^ 2)⁻¹) 1 (-2) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m - 1 ≠ 0 := by simpa [sub_eq_add_neg] using hm
  have hn2 : b * (m + -1 * 1) ≠ 0 := by
    rw [show b * (m + -1 * 1) = (m - 1) * b by ring]
    exact mul_ne_zero (hn1) (H3)
  refine ⟨⟨hp3.1, H5⟩, ⟨⟨hp1.1, hn2⟩, H3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : m + -1 * 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize eD1 : m + -1 * 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction.conditions rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction.body rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction.result rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have hi := (hs (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))
        (by simp [rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction])).2
      have hm : env "m" + (-1 : 𝕜) ≠ 0 := by
        intro hz
        apply hi
        refine ⟨1, (I.toInt?_eq _ _).2 ?_⟩
        simp [evalWithPowers, L.pow.pow_neg_one, show env "m" = 1 by linear_combination hz] <;> norm_num
      simp [rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hm]
      simpa [evalWithPowers] using (hs (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction])).2.2)
    (rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule036XPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

def rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction with
  id := "integration.rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:38"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions.conditions rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions.body rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions.result rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions, rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hm, H2⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := x) (e := m + 1) (r := P.pow x m * x) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := m + 1 + -1) (r := P.pow x m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := x) (e := m + 2) (r := P.pow x m * x ^ 2) 1 2 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hn1 : m + 1 ≠ 0 := by simpa using hm
  have hn2 : a * (m + 1) ≠ 0 := by
    rw [show a * (m + 1) = a * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨hp3.1, H5⟩, ⟨⟨hp1.1, hn2⟩, H2⟩, ?_⟩
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a + b * x ^ 2 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction.conditions rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction.body rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction.result rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (by
      intro env hs
      have hi := (hs (.nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))))
        (by simp [rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction])).2
      have hm : env "m" + (1 : 𝕜) ≠ 0 := by
        intro hz
        apply hi
        refine ⟨0, (I.toInt?_eq _ _).2 ?_⟩
        simp [evalWithPowers, L.pow.pow_neg_one, show env "m" = -1 by linear_combination hz] <;> norm_num
      simp [rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hm]
      simpa [evalWithPowers] using (hs (.ne (.var "a") (.int 0)) (by simp [rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction])).2.2)
    (rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .real := rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction_holds_real : rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction.HoldsForAllExponents .real := rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction_holds_complex : rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_02Rule037XPowerOverQuadraticBinomialReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction with
  id := rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

def rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:27"
  conditions := [.ne (.app2 .add (.var "m") (.int 1)) (.int 0),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body
        rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "c" = c, env "m" = m, env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨H6, H3⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have H1 : c ≠ 0 := fun h => (L.pow.ne_zero _ _ H7) (by simp [h])
  have hp1 := L.shift (v := c * x) (e := m + 1) (r := P.pow (c
      * x) (m) * (c * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x ^ 2) (e := p + 1) (r := P.pow (a + b * x ^ 2) p * (a + b
      * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c * x) (e := m + 1 + -1) (r := P.pow (c
      * x) (m)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * x ^ 2) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ 2) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := c * x) (e := m + 2) (r := P.pow (c
      * x) (m) * (c * x) ^ 2) 1 2 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  refine ⟨⟨hp5.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H3) (H1)) (H6)⟩,
      mul_ne_zero (mul_ne_zero (H3) (pow_ne_zero _ (H1))) (H6)⟩, ?_⟩
  generalize P.pow (a + b * x ^ 2) p = X1 at *
  generalize P.pow (c * x) (m) = X2 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate.result rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions]))
    (rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws L)

theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
    rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_02_02Rule026XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule035XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real
