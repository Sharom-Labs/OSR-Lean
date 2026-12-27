module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsSqrtQuarticSubstitutionComplex -- shake: keep (export reads the proof through this layout module)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RuleApplicability
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_01.RuleLemmas
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_02_02_01Rule021QuarticPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x" rubi01_02_02_01Rule021QuarticPowerRewriting.conditions
    rubi01_02_02_01Rule021QuarticPowerRewriting.body rubi01_02_02_01Rule021QuarticPowerRewriting.result rubi01_02_02_01Rule021QuarticPowerRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  obtain ⟨k,hk⟩ := (guards (.int (.var "p")) (by simp [rubi01_02_02_01Rule021QuarticPowerRewriting])).2
  change I.toInt? (env "p") = some k at hk
  have hP : env "p" = (k:K) := (I.toInt?_eq _ _).1 hk
  have h2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have h4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have h2k : I.toInt? (2*env "p")=some (2*k) := (I.toInt?_eq _ _).2 (by rw [hP];push_cast;ring)
  have fact (z:K) : env "b"*z^2+env "c"*z^4=z^2*(env "b"+env "c"*z^2) := by ring
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    simp [rubi01_02_02_01Rule021QuarticPowerRewriting,Defined,eval,h2,h4,hk] at hz
    simp [Defined,eval,h2,h2k,hk]
    by_cases sign : k<0
    · have h := hz sign
      rw [fact] at h
      have nb := right_ne_zero_of_mul h
      have zz : z≠0 := by intro eq;subst z;simp at h
      simp_all
    · simp [sign,show ¬ 2*k<0 by omega]
  · simp [rubi01_02_02_01Rule021QuarticPowerRewriting,eval,h2,h4,hk,h2k]
    rw [fact,mul_zpow]
    norm_cast
    rw [zpow_mul]
    norm_num

theorem rubi01_02_02_01Rule021QuarticPowerRewriting_holds_real_integer_exponents : rubi01_02_02_01Rule021QuarticPowerRewriting.Holds .real := rubi01_02_02_01Rule021QuarticPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_01Rule021QuarticPowerRewriting_holds_complex_integer_exponents : rubi01_02_02_01Rule021QuarticPowerRewriting.Holds .complex := rubi01_02_02_01Rule021QuarticPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology

def rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate : CalculusRule := {rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution with
  id := rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.id++"Nondegenerate"
  conditions := []++[.ne (_root_.OSR.Toolkit.variableExpression "c") (_root_.OSR.Toolkit.integerExpression 0)]}

theorem rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate.Holds .real := by
  intro env guards t src
  have nc : env "c"≠0 := by
    have H := (guards (.ne (_root_.OSR.Toolkit.variableExpression "c") (_root_.OSR.Toolkit.integerExpression 0)) (by simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution])).2.2
    simpa [eval] using H
  let b := env "b"
  let c := env "c"
  have pos := (Toolkit.integrand_defined_iff_quartic_binomial_pos env t).mp src.self_of_nhds
  have s0 : Toolkit.sqrtOfQuarticBinomialValue b c t ≠0 := (Real.sqrt_pos.mpr pos).ne'
  have t0 : t≠0 := by intro eq; simp [Toolkit.quarticBinomialValue,eq] at pos
  have nz : 1-b*Toolkit.xOverSqrtOfQuarticBinomialValue b c t^2≠0 := by
    intro eq
    have hh := Toolkit.quartic_substitution_identity b c t pos
    rw [eq,zero_mul] at hh
    exact mul_ne_zero nc (pow_ne_zero _ t0) hh.symm
  have Tval : substitutedValueAt FieldInterpretation.real env rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.substs "x" "I1" t=Toolkit.xOverSqrtOfQuarticBinomialValue b c t := by
    simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,substitutedValueAt,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Toolkit.xOverSqrtOfQuarticBinomialValue,Toolkit.sqrtOfQuarticBinomialValue,Toolkit.quarticBinomialValue,b,c]
  have Hd : HasDerivAt (Toolkit.quarticBinomialValue b c) (2*b*t+4*c*t^3) t := by
    convert (((hasDerivAt_pow 2 t).const_mul b).add ((hasDerivAt_pow 4 t).const_mul c)) using 1
    · rfl
    · norm_num
      ring
  have Hs := (Real.hasDerivAt_sqrt pos.ne').comp t Hd
  have Ht := (hasDerivAt_id' t).mul (Hs.inv s0)
  refine ⟨?_,?_⟩
  · intro i mem
    simp only [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [src] with x hx
      intro g eq
      simp only [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simpa [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,Defined] using hx
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.substs "x" "I1" t), Defined FieldInterpretation.real (Function.update env "x" u) _root_.OSR.Toolkit.reciprocalOfOneMinusBTimesXSquared
      rw [Tval]
      have cv : ContinuousAt (fun x:ℝ => 1-b*x^2) (Toolkit.xOverSqrtOfQuarticBinomialValue b c t) := by fun_prop
      filter_upwards [cv.eventually_ne nz] with x hn
      simpa [Defined,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_neg_one,sub_eq_add_neg,b] using hn
  · intro Φ deriv
    have slope := deriv ("I1",_root_.OSR.Toolkit.reciprocalOfOneMinusBTimesXSquared) (by simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution])
    change HasDerivAt (Φ "I1") (eval FieldInterpretation.real (Function.update env "x" (substitutedValueAt FieldInterpretation.real env rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.substs "x" "I1" t)) _root_.OSR.Toolkit.reciprocalOfOneMinusBTimesXSquared) (substitutedValueAt FieldInterpretation.real env rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.substs "x" "I1" t) at slope
    rw [Tval] at slope
    simp [eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_neg_one] at slope
    refine ⟨Eventually.of_forall (fun _ => by simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,Defined]),?_⟩
    have der := (slope.comp t Ht).neg
    convert der using 1
    · funext y
      simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one,Toolkit.xOverSqrtOfQuarticBinomialValue,Toolkit.sqrtOfQuarticBinomialValue,Toolkit.quarticBinomialValue,b,c]
    · simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate,rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution,eval,FieldInterpretation.real,Toolkit.intValue_real_two,Toolkit.intValue_real_four,Toolkit.intValue_real_neg_one]
      change (Toolkit.sqrtOfQuarticBinomialValue b c t)⁻¹ = -((1 + -(b*Toolkit.xOverSqrtOfQuarticBinomialValue b c t^2))⁻¹ * ((Toolkit.sqrtOfQuarticBinomialValue b c t)⁻¹ + t*(-((Toolkit.sqrtOfQuarticBinomialValue b c t)⁻¹*(2:ℝ)⁻¹*(2*b*t+4*c*t^3))/(Toolkit.sqrtOfQuarticBinomialValue b c t)^2)))
      have sq : Toolkit.sqrtOfQuarticBinomialValue b c t ^ 2 = b*t^2+c*t^4 := Real.sq_sqrt pos.le
      rw [←sub_eq_add_neg]
      field_simp
      nlinarith [Toolkit.quartic_substitution_identity b c t pos, sq]

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_02_01Rule022SqrtQuarticClosedForm_applies_somewhere_real_with_nonzero_integrand : Toolkit.RuleAppliesAtOneWithNonzeroIntegrand FieldInterpretation.real rubi01_02_02_01Rule022SqrtQuarticClosedForm := by
  let sample : String → ℝ := fun _ => 1
  refine ⟨sample,?_,?_,?_⟩
  · projectNum [rubi01_02_02_01Rule022SqrtQuarticClosedForm,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]
  · filter_upwards [eventually_gt_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    projectNum [rubi01_02_02_01Rule022SqrtQuarticClosedForm,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]; positivity
  · projectNum [rubi01_02_02_01Rule022SqrtQuarticClosedForm,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none,sample]

theorem rubi01_02_02_01Rule022SqrtQuarticClosedForm_not_holds_real_with_any_added_conditions (extra : List Condition) (env : String → ℝ) (t : ℝ)
    (gs : ∀ c ∈ rubi01_02_02_01Rule022SqrtQuarticClosedForm.conditions ++ extra,c.Holds FieldInterpretation.real env)
    (src : ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" z) rubi01_02_02_01Rule022SqrtQuarticClosedForm.body) :
    ¬ ({rubi01_02_02_01Rule022SqrtQuarticClosedForm with conditions := rubi01_02_02_01Rule022SqrtQuarticClosedForm.conditions ++ extra} : CalculusRule).Holds .real := by
  apply not_antiderivativeHoldsUnderConditions_of_result_not_defined env t gs src
  projectNum [rubi01_02_02_01Rule022SqrtQuarticClosedForm,Defined,eval,FieldInterpretation.real,Condition.Holds,Toolkit.intValue_real_neg_one,Toolkit.intValue_real_zero,Toolkit.intValue_real_one,Toolkit.intValue_real_two,Toolkit.intValue_real_three,Toolkit.intValue_real_four,Toolkit.intValue_real_three_halves_eq_none]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_02_02_01Rule022SqrtQuarticClosedForm_not_holds_real_integer_exponents : ¬ rubi01_02_02_01Rule022SqrtQuarticClosedForm.Holds .real := by
  obtain ⟨env,gs,src,_⟩ := rubi01_02_02_01Rule022SqrtQuarticClosedForm_applies_somewhere_real_with_nonzero_integrand
  exact rubi01_02_02_01Rule022SqrtQuarticClosedForm_not_holds_real_with_any_added_conditions [] env 1 (by simpa using gs) src

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.1 #28: rewriting as the same integral. -/
theorem rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.body rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_01Rule028QuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1221c26` with the condition `b ≠ 0`. -/
def rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_01Rule026QuarticPowerReduction with
    id := rubi01_02_02_01Rule026QuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.1 #26: raising `p` by 1. -/
theorem rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.body
        rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.result
      rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate, rubi01_02_02_01Rule026QuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨-, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬x ^ 2 = 0 ∨ P.powDefined (x ^ 2) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := K.ne_zero _ _ hba
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, (¬b = 0 ∧ ¬p + 1 = 0) ∧ ¬x = 0 ∨ P.powDefined (2 * b * (p + 1) * x) (-1) := by
    filter_upwards [hba] with x hba
    have hba0 := K.ne_zero _ _ hba
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _))).fun_mul
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_02_01Rule023QuarticPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_01Rule023QuarticPowerReduction.conditions rubi01_02_02_01Rule023QuarticPowerReduction.body rubi01_02_02_01Rule023QuarticPowerReduction.result rubi01_02_02_01Rule023QuarticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_01Rule023QuarticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule023QuarticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Hg1, H1, H2, H3⟩ := hc
  obtain rfl : p = (k1 : 𝕜) + 1 / 2 := by linear_combination hi1
  have hr1 := L.root_of_half _ _ (k1 + 1) hF (by push_cast; ring)
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF)
      (by linear_combination (x * (b + c * x ^ 2)) * h)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn1 2 0 (by ring)
      (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hn2 : b + c * x ^ 2 ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by linear_combination x ^ 2 * h)
  have hb1 : (b * x ^ 2 + c * x ^ 4) ^ k1 = (x ^ k1) ^ 2 * (b + c * x ^ 2) ^ k1 := by
    rw [show b * x ^ 2 + c * x ^ 4 = x ^ (2 : ℤ) * (b + c * x ^ 2) by rw [zpow_ofNat]; ring,
        mul_zpow, ← zpow_mul x, show (2 : ℤ) * k1 = 2 * k1 by ring, hz1]
  have hp1 := L.pow_eq_of_half_integer_exponent (v := b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2) (r := I.root (b
      * x ^ 2 + c * x ^ 4) 2 * ((x ^ k1) ^ 2 * (b + c * x ^ 2) ^ k1)) k1 hF
      (by ring) (by rw [hb1])
  have hz2 : x ^ (2 * k1 + 2) = (x ^ k1) ^ 2
      * x ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn1 2 2 (by ring) (by simp only [zpow_ofNat])
  have hz3 : (b + c * x ^ 2) ^ (k1 + 1) = (b + c * x ^ 2) ^ k1 * (b + c
      * x ^ 2) := zpow_eq_of_exponent_shift (n := k1) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hb2 : (b * x ^ 2 + c * x ^ 4) ^ (k1 + 1) = (x ^ k1) ^ 2 * x ^ 2 * ((b + c * x ^ 2) ^ k1
      * (b + c * x ^ 2)) := by
    rw [show b * x ^ 2 + c * x ^ 4 = x ^ (2 : ℤ) * (b + c * x ^ 2) by rw [zpow_ofNat]; ring,
        mul_zpow, ← zpow_mul x, show (2 : ℤ) * (k1 + 1) = 2 * k1 + 2 by ring, hz2, hz3]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := b * x ^ 2 + c * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1) (r := I.root (b
      * x ^ 2 + c * x ^ 4) 2 * ((x ^ k1) ^ 2 * x ^ 2 * ((b + c * x ^ 2) ^ k1 * (b + c
      * x ^ 2)))) (k1 + 1) (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by push_cast; ring) (by rw [hb2])
  have hp3 := L.pow_eq_of_half_integer_exponent (v := b * x ^ 2 + c
      * x ^ 4) (e := (k1 : 𝕜) + 1 / 2 + 1 + -1) (r := I.root (b * x ^ 2 + c * x ^ 4) 2
      * ((x ^ k1) ^ 2 * (b + c * x ^ 2) ^ k1)) k1 (L.root_pow _ _ hr1 (L.pow.ne_zero _ _ hF))
      (by ring) (by rw [hb1])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn3 : x ^ 2 ≠ 0 := by
    rw [show x ^ 2 = x ^ 2 by ring]
    exact pow_ne_zero _ hn1
  have hn4 : 4 * (k1 : 𝕜) + 3 ≠ 0 := fun h => O.combination _ _ _ _ 1 3 3 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn5 : c * (4 * ((k1 : 𝕜) + 1 / 2) + 1) * x ^ 3 ≠ 0 := by
    rw [show c * (4 * ((k1 : 𝕜) + 1 / 2) + 1) * x ^ 3 = c * (4 * (k1 : 𝕜) + 3)
        * x ^ 3 by (field_simp; ring)]
    exact mul_ne_zero (mul_ne_zero (H2) (hn4)) (pow_ne_zero _ hn1)
  have hn6 : c * (4 * ((k1 : 𝕜) + 1 / 2) + 1) ≠ 0 := by
    rw [show c * (4 * ((k1 : 𝕜) + 1 / 2) + 1) = c * (4 * (k1 : 𝕜) + 3) by (field_simp; ring)]
    exact mul_ne_zero (H2) (hn4)
  refine ⟨⟨hp1.1, hn3⟩, ⟨⟨hp2.1, hn5⟩, hn6⟩, ?_⟩
  have hn7 : 4 * ((k1 : 𝕜) + 1 / 2) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.root (b * x ^ 2 + c * x ^ 4) 2 = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (b + c * x ^ 2) ^ k1 = X3 at *
  generalize eD1 : 4 * ((k1 : 𝕜) + 1 / 2) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_02_02_01Rule023QuarticPowerReduction_holds_real : rubi01_02_02_01Rule023QuarticPowerReduction.HoldsForAllExponents .real := rubi01_02_02_01Rule023QuarticPowerReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_02_02_01Rule023QuarticPowerReduction_holds_complex : rubi01_02_02_01Rule023QuarticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_01Rule023QuarticPowerReduction_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution_holds_real_integer_exponents : rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitution, rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate, Toolkit.variableExpression, Toolkit.integerExpression]) (by simp)
    rubi01_02_02_01Rule024OneOverSqrtQuarticSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_01Rule026QuarticPowerReduction_holds_complex : rubi01_02_02_01Rule026QuarticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule026QuarticPowerReduction, rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_01Rule026QuarticPowerReduction_holds_real : rubi01_02_02_01Rule026QuarticPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_01Rule026QuarticPowerReduction, rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_01Rule026QuarticPowerReductionNondegenerate_holds_real.off_all_cuts_real
