module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_03.StatedRules001To008
public import OSR.Toolkit.MonomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Tangent

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate : CalculusRule := { rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting with
  id := rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.id ++ "Nondegenerate"
  conditions := [(.int (.var "n"))] ++ [(.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n"))), (.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 600000 in
theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hp] at hs
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have guard0 := gs _ (show ((.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n")))) ∈ rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.conditions by simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate])
  have guard1 := gs _ (show ((.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))) ∈ rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.conditions by simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate])
  have q0 : intValue? (env "p"+(-env "n")) = some (p+(-n)) := (intValue?_eq_some_iff _ _).2 (by rw [en,ep]; push_cast; ring)
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hm,hn,hp,q0] at guard0
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hm,hn,hp,q0] at guard1
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.body) :
      Real.tan (env "e"+env "f"*v) ≠ 0 ∧ (p<0 → env "g"≠0) ∧ (m<0 → env "a"+env "b"*Real.tan (env "e"+env "f"*v) ≠ 0) ∧ (n<0 → env "c"+env "d"*Real.cot (env "e"+env "f"*v) ≠ 0) := by
    norm_num [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv
    exact ⟨by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero (by tauto) (by tauto),by tauto,by tauto,by tauto⟩
  have bin (v:ℝ) (hU:Real.tan (env "e"+env "f"*v) ≠ 0) : env "d"+env "c"*Real.tan (env "e"+env "f"*v)=(env "c"+env "d"*Real.cot (env "e"+env "f"*v))*Real.tan (env "e"+env "f"*v) := by
    rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos] at *
    obtain ⟨ss,cc⟩ := div_ne_zero_iff.mp hU
    field_simp
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have pp := point v hv
    have B := bin v pp.1
    norm_num [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    rw [B]
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    exact guard0
  · have slope := slopes _ (show rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.integrals[0]! ∈ rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.integrals by simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate])
    norm_num [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at slope ⊢
    have H := (point t source.self_of_nhds).1
    apply (slope.const_mul ((env "g")^n)).congr_deriv
    rw [bin t H]
    exact Section04.zpow_mul_zpow_distribute_factor _ _ _ _ _ _ _ H guard0 guard1

set_option maxHeartbeats 600000 in
theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.Holds .complex := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hp] at hs
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have guard0 := gs _ (show ((.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n")))) ∈ rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.conditions by simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate])
  have guard1 := gs _ (show ((.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))) ∈ rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.conditions by simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate])
  have q0 : intValue? (env "p"+(-env "n")) = some (p+(-n)) := (intValue?_eq_some_iff _ _).2 (by rw [en,ep]; push_cast; ring)
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.complex,hm,hn,hp,q0] at guard0
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.complex,hm,hn,hp,q0] at guard1
  have point (v:ℂ) (hv : Defined .complex (Function.update env "x" v) rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.body) :
      Complex.tan (env "e"+env "f"*v) ≠ 0 ∧ (p<0 → env "g"≠0) ∧ (m<0 → env "a"+env "b"*Complex.tan (env "e"+env "f"*v) ≠ 0) ∧ (n<0 → env "c"+env "d"*Complex.cot (env "e"+env "f"*v) ≠ 0) := by
    norm_num [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv
    exact ⟨by rw [Complex.tan_eq_sin_div_cos]; exact div_ne_zero (by tauto) (by tauto),by tauto,by tauto,by tauto⟩
  have bin (v:ℂ) (hU:Complex.tan (env "e"+env "f"*v) ≠ 0) : env "d"+env "c"*Complex.tan (env "e"+env "f"*v)=(env "c"+env "d"*Complex.cot (env "e"+env "f"*v))*Complex.tan (env "e"+env "f"*v) := by
    rw [Complex.cot_eq_cos_div_sin,Complex.tan_eq_sin_div_cos] at *
    obtain ⟨ss,cc⟩ := div_ne_zero_iff.mp hU
    field_simp
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have pp := point v hv
    have B := bin v pp.1
    norm_num [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    rw [B]
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    exact guard0
  · have slope := slopes _ (show rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.integrals[0]! ∈ rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.integrals by simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate])
    norm_num [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting,rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at slope ⊢
    have H := (point t source.self_of_nhds).1
    apply (slope.const_mul ((env "g")^n)).congr_deriv
    rw [bin t H]
    exact Section04.zpow_mul_zpow_distribute_factor _ _ _ _ _ _ _ H guard0 guard1

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.2.3 #1: rewriting as the same integral. -/
theorem rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated.conditions
      rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated.body rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated.result
      rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated_holds_real : rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated_holds_complex : rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_03Rule001TanPowerTimesTwoPowersOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.3.2.3 #2: pulling the integer powers through. -/
theorem rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting.conditions
      rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting.body rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting.result
      rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.cot_ne _ h
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.tan_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d + c * I.fn .cot (e + f * x) = (c + d * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.cot_of _ s0
        | (exact K.defined_of_eq_add_int ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | (rw [e2 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h6x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.fn .cot (e + f * t)) p = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  generalize c + d * I.tan (e + f * t) = B2 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ c0, zpow_add₀ n_g]
  field_simp

theorem rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting_holds_real : rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting_holds_complex : rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_03Rule002CotPowerTimesTwoPowersOfLinearInTanRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.3.2.3 #3: pulling the integer powers through. -/
theorem rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting.conditions
      rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting.body rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting.result
      rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.cot_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.tan (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.tan_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.tan (e + f * x) = (a + b * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      d + c * I.tan (e + f * x) = (c + d * I.fn .cot (e + f * x)) * I.tan (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h2.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.tan_of _ c0
        | (exact K.defined_of_eq_add_int ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | (rw [e2 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h6x) (z1 x s0 c0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0 c0]
  rw [e2 t s0 c0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.tan (e + f * t)) p = W at *
  generalize a + b * I.fn .cot (e + f * t) = B1 at *
  generalize c + d * I.fn .cot (e + f * t) = B2 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ c0, zpow_add₀ n_g]
  field_simp

theorem rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting_holds_real : rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting_holds_complex : rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_03Rule003TanPowerTimesTwoPowersOfLinearInCotRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.3.2.3 #6: pulling the integer powers through. -/
theorem rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.conditions
      rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.body rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.result
      rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨P0, hi_p⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_p := (I.toInt?_eq _ _).1 hi_p
  subst hi_p
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩ := hF
  have hc : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.tan_ne _ h
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h5] with x h
    exact fc.cot_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → I.fn .cot (e + f * x) ≠ 0 := by
    intro x s0 c0
    simp [fc.cot_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.cos (e + f * x) ≠ 0 → 
      b + a * I.fn .cot (e + f * x) = (a + b * I.tan (e + f * x)) * I.fn .cot (e + f * x) := by
    intro x s0 c0
    simp only [fc.tan_eq, fc.cot_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑P0 : 𝕜) = ((M0 + P0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, hc, h2, h4, h6] with x s0 c0 h2x h4x h6x
      first
        | exact fc.cot_of _ s0
        | exact h6x
        | (rw [e1 x s0 c0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0 c0)))
        | exact K.int_defined _ _ (by simp [fc.cot_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.cot_eq, *]))
  have s0 := hs.self_of_nhds
  have c0 := hc.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  have h6t := K.ne_zero _ _ h6.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0 c0]
  generalize P.pow (c + d * I.fn .cot (e + f * t)) n = W at *
  generalize a + b * I.tan (e + f * t) = B1 at *
  clear h
  simp only [fc.tan_eq, fc.cot_eq] at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  simp only [mul_zpow, inv_zpow, zpow_add₀ s0, zpow_add₀ c0]
  field_simp

theorem rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_real : rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_complex : rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_03Rule006TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.2.3 #5: rewriting as another integral. -/
theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (cot : ∀ z, I.fn .cot z = I.cos z * (I.sin z)⁻¹) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.conditions
      rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.body
      rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.result rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, hg1, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.tan (e + f * x)) p := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.fn .cot (e + f * x)) k := by tauto
  have e1 (z : 𝕜) (h : I.tan z ≠ 0) :
      c + d * I.fn .cot z = (d + c * I.tan z) * (I.tan z)⁻¹ := by
    have e2 : I.fn .cot z = (I.tan z)⁻¹ := by
      rw [cot, tri.1, mul_inv, inv_inv, mul_comm]
    rw [e2]
    field_simp
    ring
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c * I.tan (e + f * x)) k :=
    (hb1.and hb2).mono fun x h => K.int_defined _ k (left_ne_zero_of_mul
      (e1 _ (right_ne_zero_of_mul (K.ne_zero _ _ h.1)) ▸ K.ne_zero _ _ h.2))
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (g * I.tan (e + f * x)) (p + -k) :=
    hb1.mono fun x h => by simpa using K.defined_add_int (-k) h
  refine ⟨by tauto, fun Φ h1 => ⟨hg1, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hb0 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul hb0
  have hT0 := right_ne_zero_of_mul hb0
  rw [e1 _ hT0, K.pow_eq_pow_mul_zpow (p := p) (-k) hb0 (by push_cast; ring)]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  have h3 := zpow_ne_zero k hg0
  have h4 := zpow_ne_zero k hT0
  field_simp

theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_real : rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients Toolkit.real_cot_eq_cos_mul_inv_sin

theorem rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_off_all_cuts : rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_02_03Rule005TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_cot_eq_cos_mul_inv_sin

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate : CalculusRule := { rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewriting with
  id := rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "q"))) (.or (.int (.app2 .mul (.app2 .add
      (.var "q") (.int (-1))) (.pow (.int 2) (.int (-1))))) (.nint (.var "q"))), .or (.int
      (.app2 .mul (.var "p") (.var "q"))) (.or (.int (.app2 .mul (.app2 .add (.var "q") (.int
      (-1))) (.pow (.int 2) (.int (-1))))) (.gt (.var "g") (.int 0)))] }

theorem rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate.conditions rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate.body
        rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate.result rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate, rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "q" = q, env "p" = p, env "a" = a,
      env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨⟨H1, H2⟩, H3⟩, H4, H5⟩, H6, H7⟩ := hF
  have hp1 := L.shift (v := I.tan (e + f * x)) (e := q + -1) (r := P.pow (I.tan (e + f * x)) q *
      (I.tan (e + f * x))⁻¹) 1 (-1) H2 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hd1 : P.powDefined (g * P.pow (I.tan (e + f * x)) q) p := (show g * P.pow (I.tan
      (e + f * x)) q = g * P.pow (I.tan (e + f * x)) q by ring) ▸ H3
  have hn1 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
      linear_combination P.pow (I.tan (e + f * x)) q * h)
  have hl1 : P.powDefined (g * I.tan (e + f * x)) (p * q) := Mo.powDefined_const_mul_of_nested_power H2 hd1 hn1 (fun ⟨u,
      hu⟩ ⟨w, hw⟩ => ⟨1 * u * w + (0) * w + 0, by
      push_cast; linear_combination (1 * q) * hu + ((1 : 𝕜) * u + (0)) * hw⟩) (Ho1.imp (fun ⟨z,
        hz⟩ => ⟨1 * z + 0, by push_cast; linear_combination 1 * hz⟩) fun h => by
        simpa only [sub_eq_add_neg] using h) (Ho2.imp (fun ⟨z, hz⟩ => ⟨1 * z + 0,
          by push_cast; linear_combination 1 * hz⟩) fun h => by simpa only [sub_eq_add_neg] using h)
  have hp2 := L.shift (v := g * P.pow (I.tan (e + f * x)) q) (e := p + -1) (r := P.pow (g * P.pow
      (I.tan (e + f * x)) q) p * (g * P.pow (I.tan (e + f * x)) q)⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := g * I.tan (e + f * x)) (e := p * q + -1) (r := P.pow (g * I.tan
      (e + f * x)) (p * q) * (g * I.tan (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H6, hl1⟩, H6, H5⟩, H6, H7⟩, ⟨⟨⟨⟨H6, H2⟩, H3⟩, ⟨H6, hl1⟩, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, fun ψ => ?_⟩
  have hx1 : P.pow (g * I.tan (e + f * x)) (p * q) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (I.tan (e + f * x)) q ≠ 0 := (L.pow_ne H2)
  have hx3 : I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H2)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow X1 q = X2 at *
  generalize P.pow (a + b * X1) m = X3 at *
  generalize P.pow (c + d * X1) n = X4 at *
  generalize P.pow (g * X2) p = X5 at *
  generalize P.pow (g * X1) (p * q) = X6 at *
  field_simp
  ring

theorem rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate_holds_real : rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_03_02_03Rule004TanPowerTimesTwoPowersOfLinearInTanRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

def rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate : CalculusRule := { rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting with
  id := rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "n")) (.nint (.var "p")), .or (.int (.var "n")) (.gt (.var "g")
      (.int 0))] }

theorem rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.conditions rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.body
        rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.result rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate, rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  simp only [L.fn.tan_eq, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq] at hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3, H4⟩, H5, H6⟩ := hF
  have hl1 : P.powDefined (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n :=
      Mo.powDefined_of_powDefined_not_int L.pow H2 Ho1
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H1)
  have hn1 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H2) (by
    rw [show g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) = g * (I.sin (e + f * x) / I.cos
        (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hm1 : PowerHasValue P (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n (P.pow (g * (I.sin
      (e + f * x) * (I.cos (e + f * x))⁻¹)) n) := (PowerHasValue.of hl1).congr (by
      have hz0 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H1); have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.cot_ne _ H5); have hz2 : g ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hn3 : 1 / g ≠ 0 := by
    rw [show 1 / g = (1) / (g) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hc1 : PowerHasValue P (1 / g) n _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / g) hn3 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hx2 : I.sin (e + f * x) ≠ 0 := (L.fn.cot_ne _ H5)
  have hn6 : c * I.sin (e + f * x) + I.cos (e + f * x) * d ≠ 0 := fun h => (L.pow.ne_zero _ _ H6)
      (by
    rw [show c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) = (c * I.sin (e + f * x) + I.cos
        (e + f * x) * d) * (1 / I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring), h, zero_mul])
  have hn7 : c * I.sin (e + f * x) + I.cos (e + f * x) * d ≠ 0 := fun h => hn6
      (by linear_combination h)
  have hm2 : PowerHasValue P (d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n (P.pow (g * (I.sin
      (e + f * x) * (I.cos (e + f * x))⁻¹)) n * (P.pow (c + d * (I.cos (e + f * x) * (I.sin
      (e + f * x))⁻¹)) n * P.pow (1 / g) n)) := (Mo.mul (PowerHasValue.of hm1.1) (Mo.mul
      (PowerHasValue.of H6) hc1)).congr (by
      have hz0 : g ≠ 0 := hn1; have hz1 : I.sin (e + f * x) ≠ 0 :=
        (L.fn.cot_ne _ H5); have hz2 : c * I.sin (e + f * x) + I.cos (e + f * x) * d ≠ 0 :=
        hn7; have hz3 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H1); first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) (e := n) (r :=
      P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n * (P.pow (c + d * (I.cos
      (e + f * x) * (I.sin (e + f * x))⁻¹)) n * P.pow (1 / g) n)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) (e := n + -1) (r :=
      P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n * (g * (I.sin (e + f * x) * (I.cos
      (e + f * x))⁻¹))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) (e := n + -1)
      (r := P.pow (c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) n * (c + d * (I.cos
      (e + f * x) * (I.sin (e + f * x))⁻¹))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) (e := n + -1)
      (r := P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n * (P.pow (c + d * (I.cos
      (e + f * x) * (I.sin (e + f * x))⁻¹)) n * P.pow (1 / g) n) * (d + c * (I.sin (e + f * x) *
      (I.cos (e + f * x))⁻¹))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) (e := p + -1 * n)
      (r := P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) p * (P.pow (g * (I.sin
      (e + f * x) * (I.cos (e + f * x))⁻¹)) n)⁻¹) 1 (-1) 0 H2 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨⟨H3, hp5.1⟩, H3, H4⟩, H3, hp1.1⟩, ⟨⟨⟨⟨H3, hm1.1⟩, H5, H6⟩, ⟨H3, hp1.1⟩, mul_ne_zero
      ((L.pow_ne hl1)) (mul_ne_zero ((L.pow_ne H6)) ((L.pow_ne hc1.1)))⟩,
      ⟨fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl, fun _ => FunctionHasDerivativeAt.cot L.fn H5 rfl⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H3 rfl⟩, fun ψ => ?_⟩
  have hc2 : PowerHasValue P (1 / g) n _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / g) hn3 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn1
  have hm3 : PowerHasValue P (1 / g) n (P.pow (1 / g) n) := hc2.congr (by
      have hz0 : g ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / g) (e := n) (r := P.pow (1 / g) n) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx3 : P.pow (1 / g) n ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : P.pow (c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹)) n ≠ 0 := (L.pow_ne H6)
  have hx5 : P.pow (g * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹)) n ≠ 0 := (L.pow_ne hl1)
  have hx6 : c + d * (I.cos (e + f * x) * (I.sin (e + f * x))⁻¹) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn10 : d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) ≠ 0 := by
    rw [show d + c * (I.sin (e + f * x) * (I.cos (e + f * x))⁻¹) = ((c * I.sin (e + f * x) + I.cos
        (e + f * x) * d)) / (I.cos (e + f * x)) by
        (generalize I.sin (e + f * x) = X2 at *; generalize I.cos
          (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero (hn6) ((L.fn.tan_ne _ H1))
  generalize I.cos (e + f * x) = X1 at *
  generalize I.sin (e + f * x) = X2 at *
  generalize P.pow (g * (X2 * X1⁻¹)) p = X3 at *
  generalize P.pow (a + b * (X2 * X1⁻¹)) m = X4 at *
  generalize P.pow (c + d * (X1 * X2⁻¹)) n = X5 at *
  generalize P.pow (g * (X2 * X1⁻¹)) n = X6 at *
  generalize P.pow (1 / g) n = X7 at *
  generalize eD1 : c + d * (X1 * X2⁻¹) = D1 at *
  generalize eD2 : d + c * (X2 * X1⁻¹) = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_real : rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_03_02_03Rule008TanPowerTimesPowerOfLinearInTanTimesPowerOfLinearInCotRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi
