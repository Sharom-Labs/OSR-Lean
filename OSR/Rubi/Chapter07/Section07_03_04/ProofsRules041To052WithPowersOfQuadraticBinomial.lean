module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules030To044WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules045To056WithPowersOfQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem Section07_03_04.sinh_artanh_inv_sq (y:ℝ) (hy:y≠0) (lo:-1<y⁻¹) (hi:y⁻¹<1) :
    (Real.sinh (Real.artanh y⁻¹))^2 = (y^2-1)⁻¹ := by
  have pos : 0<1-(y⁻¹)^2 := by nlinarith [mul_pos (by linarith : 0<1-y⁻¹) (by linarith : 0<1+y⁻¹)]
  have nz : (y^2-1) ≠0 := by intro k;apply pos.ne';rw [inv_pow,show y^2=1 by linarith];norm_num
  rw [Real.sinh_artanh ⟨lo,hi⟩,div_pow,Real.sq_sqrt pos.le,inv_pow]
  field_simp [hy,nz]

end

section
open OSR OSR.Calculus

def rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate : CalculusRule := {rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution with id := rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.id ++ "Nondegenerate", conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (Toolkit.productExpression (.int (2)) (Toolkit.sumExpression (.var "q") (.int (1)))), .gt (.int (0)) (Toolkit.productExpression (.int (2)) (Toolkit.sumExpression (.var "q") (.int (1)))), .or (.int (.var "q")) (.gt (.var "d") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.Holds .real := by
  change SubstitutionHolds FieldInterpretation.real "x" rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.body rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.result rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.integrals rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.substs
  intro env gs t source
  have g0 := gs _ (show rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions[0]! ∈ rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions by simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution])
  have g2 := gs _ (show rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions[2]! ∈ rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions by simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution])
  have gc := gs _ (show Condition.ne (.var "c") (.int 0) ∈ rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions by simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution])
  norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g2 gc
  have EE : env "e"=-((env "c")^2*(env "d")) := by linarith
  rcases hq:intValue? (env "q") with _ | q
  · have hs:=source.self_of_nhds
    simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hq] at hs
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hp,hq] at hs
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq_some_iff _ _).2 (by rw [eq];push_cast;rfl)
  have hs := source.self_of_nhds
  norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hp,hq] at hs
  have base : env "d"+env "e"*t^2 ≠0 := by grind
  have hd : env "d"≠0 := by intro z;simp [EE,z] at base
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have lo : -1<env "c"*t := by tauto
  have hi : env "c"*t<1 := by tauto
  have pos : 0<1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith:0<1-env "c"*t) (by linarith:0<1+env "c"*t)]
  have angle := (Toolkit.hasDerivAt_artanh_of_mem lo hi).comp t line
  have sq : Real.cosh (Real.artanh (env "c"*t)) ^ 2 = (1-(env "c"*t)^2)⁻¹ := by
    rw [Real.cosh_artanh ⟨lo,hi⟩,div_pow,Real.sq_sqrt pos.le];simp
  have snz : Real.cosh (Real.artanh (env "c"*t)) ≠0 := by intro z;apply inv_ne_zero pos.ne';rw [←sq,z];norm_num
  have goodT := Real.continuous_cosh.continuousAt.eventually_ne snz
  have goodP : ∀ᶠ u in 𝓝 (Real.artanh (env "c"*t)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.artanh (env "c"*t))≠0 := by grind
      have cont : Continuous (fun u:ℝ=>env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z=>False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hq,hp] at hz ⊢;tauto
    · have E : substitutedValueAt FieldInterpretation.real env rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.substs "x" "I1" t = Real.artanh (env "c"*t) := by norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,substitutedValueAt]
      rw [E]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,hp,hq,h2,hd,gc]
  · have sr := slopes _ (show rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.integrals[0]! ∈ rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.integrals by simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution])
    norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,substitutedValueAt,assignmentWithSubstitutedIntegralValues,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul ((env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · have hZ : (Real.cosh (Real.artanh (env "c"*t)))^(2*(q+1)) = ((1-(env "c"*t)^2)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ pos.ne']
      have eB : env "d"+env "e"*t^2=env "d"*(1-(env "c"*t)^2) := by rw [EE];ring
      rw [eB,mul_zpow]
      generalize (1-(env "c"*t)^2)=W at pos ⊢
      field_simp [gc,pos.ne']

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.body rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.result rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
  · simp only [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    try ring

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.body rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.result rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
  · simp only [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    try ring

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.Holds .real := rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.Holds .complex := rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.Holds .real := rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_complex_integer_exponents : rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.Holds .complex := rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws_integer_exponents FieldInterpretation.complex

end

/-! Substitutions with a factor that changes sign -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.body rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.result rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H7, hp2.1⟩, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_real : rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.HoldsForAllExponents .real := rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_complex : rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.conditions rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.body rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.result rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H7, H8⟩, hp2.1⟩, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_real : rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.HoldsForAllExponents .real := rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_complex : rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
