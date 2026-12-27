module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate : CalculusRule := {rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution with id := rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.id ++ "Nondegenerate", offCutComplex := [], conditions := [.eq (.var "e") (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")), .int (Toolkit.productExpression (.int (2)) (Toolkit.sumExpression (.var "q") (.int (1)))), .gt (.int (0)) (Toolkit.productExpression (.int (2)) (Toolkit.sumExpression (.var "q") (.int (1)))), .or (.int (.var "q")) (.gt (.var "d") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate_holds_real_integer_exponents : rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.Holds .real := by
  change SubstitutionHolds FieldInterpretation.real "x" rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.conditions rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.body rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.result rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.integrals rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.substs
  intro env gs t source
  have g0 := gs _ (show rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.conditions[0]! ∈ rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.conditions by simp [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution])
  have g2 := gs _ (show rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.conditions[2]! ∈ rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.conditions by simp [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution])
  have gc := gs _ (show Condition.ne (.var "c") (.int 0) ∈ rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.conditions by simp [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution])
  norm_num [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g2 gc
  have EE : env "e"=((env "c")^2*(env "d")) := by linarith
  rcases hq:intValue? (env "q") with _ | q
  · have hs:=source.self_of_nhds
    simp [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,hq] at hs
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,hp,hq] at hs
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq_some_iff _ _).2 (by rw [eq];push_cast;rfl)
  have hs := source.self_of_nhds
  norm_num [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,hp,hq] at hs
  have base : env "d"+env "e"*t^2 ≠0 := by grind
  have hd : env "d"≠0 := by intro z;simp [EE,z] at base
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have pos : 0<1+(env "c"*t)^2 := by positivity
  have angle := (Real.hasDerivAt_arctan (env "c"*t)).comp t line
  have sq : Real.cos (Real.arctan (env "c"*t)) ^ 2 = (1+(env "c"*t)^2)⁻¹ := by
    rw [Real.cos_arctan,div_pow,Real.sq_sqrt pos.le];simp
  have snz : Real.cos (Real.arctan (env "c"*t)) ≠0 := by intro z;apply inv_ne_zero pos.ne';rw [←sq,z];norm_num
  have goodT := Real.continuous_cos.continuousAt.eventually_ne snz
  have goodP : ∀ᶠ u in 𝓝 (Real.arctan (env "c"*t)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.arctan (env "c"*t))≠0 := by grind
      have cont : Continuous (fun u:ℝ=>env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z=>False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,hq,hp] at hz ⊢ 
    · have E : substitutedValueAt FieldInterpretation.real env rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.substs "x" "I1" t = Real.arctan (env "c"*t) := by norm_num [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,substitutedValueAt]
      rw [E]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,hp,hq,h2,hd,gc]
  · have sr := slopes _ (show rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.integrals[0]! ∈ rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate.integrals by simp [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution])
    norm_num [rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionNondegenerate,rubi05_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution,Defined,eval,FieldInterpretation.real,substitutedValueAt,assignmentWithSubstitutedIntegralValues,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul ((env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · have hZ : (Real.cos (Real.arctan (env "c"*t)))^(2*(q+1)) = ((1+(env "c"*t)^2)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ pos.ne']
      have eB : env "d"+env "e"*t^2=env "d"*(1+(env "c"*t)^2) := by rw [EE];ring
      rw [eB,mul_zpow]
      generalize (1+(env "c"*t)^2)=W at pos ⊢
      field_simp [gc,pos.ne']

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion.conditions rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion.body rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion.result rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
  · simp only [rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion.integrals.map (·.1)) Φ "x" w) rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    try ring

theorem rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion.Holds .real := rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion.Holds .complex := rubi05_03_04Rule047LinearInArctanOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.conditions rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.body rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.result rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.real, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1] <;> tauto
  · simp only [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "a")).add (hΦ2.const_mul (env "b")))
    convert hD using 1
    · funext v
      simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
      all_goals ring1
    · simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, eval, FieldInterpretation.real, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

theorem rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.conditions rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.body rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.result rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℂ) = some (2) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hF0 := hF.self_of_nhds
  simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1, Condition.Holds] at hc hF0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    (try rcases hi with hi | hi) <;> subst hi <;> filter_upwards [hF] with w hw <;>
    simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, Defined, eval, FieldInterpretation.complex, i2, im1] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by
      simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1] <;> tauto
  · simp only [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    simp only [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, List.map, List.mem_cons, List.not_mem_nil, or_false,
      Function.update, ite_eq_left, ite_eq_right] at hΦ1 hΦ2
    have hD := ((hΦ1.const_mul (env "a")).add (hΦ2.const_mul (env "b")))
    convert hD using 1
    · funext v
      simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1]
      all_goals ring1
    · simp [rubi05_03_04Rule048LinearInArccotOverQuadraticBinomialExpansion, eval, FieldInterpretation.complex, i2, im1] at hΦ1 ⊢
      all_goals first
      | ring1
      | ((try casesm* _ ∧ _); field_simp <;> ring1)
      | (simp only [Complex.cot_eq_cos_div_sin, Complex.tan_eq_sin_div_cos, div_eq_zero_iff, not_or] at *; (try casesm* _ ∧ _); field_simp <;> ring1)
      | ((try obtain ⟨h1, h2⟩ := hF0); field_simp
         first
           | linear_combination (mul_inv_cancel₀ hc)
           | linear_combination (mul_inv_cancel₀ hc.1)
           | linear_combination (mul_inv_cancel₀ hc.2))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.4 #43: rewriting as another integral. -/
theorem rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.conditions
      rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.body rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.result
      rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbi h1
  generalize P.pow (a + b * I.arctan (c * t)) p = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

omit [CharZero 𝕜] in
/-- 5.3.4 #44: rewriting as another integral. -/
theorem rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.conditions
      rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.body rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.result
      rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

end

end OSR.Rubi
