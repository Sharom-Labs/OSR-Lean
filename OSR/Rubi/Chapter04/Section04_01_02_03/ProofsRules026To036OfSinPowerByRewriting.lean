module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.StatedRules001To036
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate : CalculusRule := { rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting with
  id := rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.id ++ "Nondegenerate"
  conditions := [(.int (.var "n"))] ++ [(.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n"))), (.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hp] at hs
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have guard0 := gs _ (show ((.eq (.pow (.var "g") (.var "n")) (.pow (.var "g") (.var "n")))) ∈ rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.conditions by simp [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate])
  have guard1 := gs _ (show ((.eq (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "g") (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.var "n")))))) ∈ rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.conditions by simp [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate])
  have q0 : intValue? (env "p"+(-env "n")) = some (p+(-n)) := (intValue?_eq_some_iff _ _).2 (by rw [en,ep]; push_cast; ring)
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hm,hn,hp,q0] at guard0
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hm,hn,hp,q0] at guard1
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body) :
      Real.sin (env "e"+env "f"*v) ≠ 0 ∧ (p<0 → env "g"≠0) ∧ (m<0 → env "a"+env "b"*Real.sin (env "e"+env "f"*v) ≠ 0) ∧ (n<0 → env "c"+env "d"*(Real.sin (env "e"+env "f"*v))⁻¹ ≠ 0) := by
    norm_num [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv
    tauto
  have bin (v:ℝ) (hU:Real.sin (env "e"+env "f"*v) ≠ 0) : env "d"+env "c"*Real.sin (env "e"+env "f"*v)=(env "c"+env "d"*(Real.sin (env "e"+env "f"*v))⁻¹)*Real.sin (env "e"+env "f"*v) := by
    field_simp [hU]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have pp := point v hv
    have B := bin v pp.1
    norm_num [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    rw [B]
    simp only [ne_eq,mul_eq_zero,not_or] at *
    tauto
  · filter_upwards [source] with v hv
    norm_num [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    exact guard0
  · have slope := slopes _ (show rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals[0]! ∈ rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.integrals by simp [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate])
    norm_num [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting,rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,hp,q0,RealFunctions.sec,RealFunctions.csc] at slope ⊢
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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.3 #26: rewriting as the same integral. -/
theorem rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated.conditions
      rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated.body rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated.result
      rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_real : rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_complex : rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule026SinPowerTimesTwoPowersOfLinearInSinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.2.3 #27: pulling the integer powers through. -/
theorem rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting.conditions
      rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting.body rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting.result
      rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d + c * I.sin (e + f * x) = (c + d * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑M0 : 𝕜) + (↑N0 : 𝕜) = ((M0 + N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  have n_g : g ≠ 0 := by
    intro h0
    exact K.ne_zero _ _ h1.self_of_nhds (by rw [h0, zero_mul])
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3, h5] with x s0 h1x h3x h5x
      first
        | (exact K.defined_of_eq_add_int ((-M0) + (-N0)) h1x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0)))
        | (rw [e2 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h5x) (z2 x s0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-N0)) h1t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.sin (e + f * t)) p = W at *
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  generalize c + d * I.fn .csc (e + f * t) = B2 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_g]
  field_simp

theorem rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting_holds_real : rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting_holds_complex : rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule027SinPowerTimesTwoPowersOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.1.2.3 #30: pulling the integer powers through. -/
theorem rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions
      rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result
      rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨M0, hi_m⟩, ⟨P0, hi_p⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_p := (I.toInt?_eq _ _).1 hi_p
  subst hi_p
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h3] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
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
      filter_upwards [hs, h1, h2, h4] with x s0 h1x h2x h4x
      first
        | exact fc.csc_of _ s0
        | exact h4x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h2x) (z1 x s0)))
        | exact K.int_defined _ _ (by simp [fc.csc_eq, *])
        | exact Or.inl (zpow_ne_zero _ (by simp [fc.csc_eq, *]))
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (c + d * I.fn .csc (e + f * t)) n = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_add₀ s0]
  field_simp

theorem rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real : rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule030SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.1.2.3 #33: pulling the integer powers through. -/
theorem rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting.conditions
      rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting.result
      rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨-, -, ⟨M0, hi_m⟩, ⟨N0, hi_n⟩⟩ := hcs
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.fn .csc (e + f * x) = (a + b * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have e2 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d + c * I.fn .csc (e + f * x) = (c + d * I.sin (e + f * x)) * I.fn .csc (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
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
      filter_upwards [hs, h2, h3, h4] with x s0 h2x h3x h4x
      first
        | exact fc.csc_of _ s0
        | (exact K.defined_of_eq_add_int ((-M0) + (-N0)) h2x (by push_cast; ring))
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z1 x s0)))
        | (rw [e2 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h4x) (z1 x s0)))
  refine ⟨K.int_defined _ _ n_g, ?_⟩
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  have h4t := K.ne_zero _ _ h4.self_of_nhds
  refine (h.const_mul _).congr_deriv ?_
  rw [e1 t s0]
  rw [e2 t s0]
  rw [K.pow_eq_pow_mul_zpow ((-M0) + (-N0)) h2t (show p + (-(↑M0 : 𝕜)) + (-(↑N0 : 𝕜)) = p +
    (((-M0) + (-N0) : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (g * I.fn .csc (e + f * t)) p = W at *
  generalize a + b * I.sin (e + f * t) = B1 at *
  generalize c + d * I.sin (e + f * t) = B2 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_neg, zpow_add₀ s0, zpow_add₀ n_g]
  field_simp

theorem rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting_holds_complex : rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule033CscPowerTimesTwoPowersOfLinearInSinRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.1.2.3 #36: pulling the integer powers through. -/
theorem rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions
      rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result
      rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, ⟨N0, hi_n⟩, ⟨P0, hi_p⟩⟩ := hcs
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  have hi_p := (I.toInt?_eq _ _).1 hi_p
  subst hi_p
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h1] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      d + c * I.sin (e + f * x) = (c + d * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : (↑N0 : 𝕜) + (↑P0 : 𝕜) = ((N0 + P0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h2, h3, h5] with x s0 h2x h3x h5x
      first
        | exact h3x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h5x) (z2 x s0)))
        | exact K.int_defined _ _ (by simp [*])
        | exact Or.inl (zpow_ne_zero _ (by simp [*]))
  have s0 := hs.self_of_nhds
  have h2t := K.ne_zero _ _ h2.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  have h5t := K.ne_zero _ _ h5.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize P.pow (a + b * I.sin (e + f * t)) m = W at *
  generalize c + d * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, inv_zpow, zpow_add₀ s0]
  field_simp

theorem rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real : rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_02_03Rule036CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 4.1.2.3 #28: the prefactor `(g csc)ᵖ (g sin)ᵖ` is locally constant. -/
theorem rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting_holds_real : rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting.conditions
    rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting.body rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting.result
      rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_02_03Rule028SinPowerTimesTwoPowersOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hd, h1, h2⟩, -, h3⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (g * (FieldInterpretation.real.sin (e + f * x))⁻¹) p :=
    hd.mono fun x h => Section04.real_powDefined_mul_inv h
  refine ⟨⟨⟨⟨h1, h2⟩, h1, h3⟩, ⟨h1, hn⟩, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨⟨h1, hn⟩, hd⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hd.self_of_nhds hn.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (g * FieldInterpretation.real.sin _) p)] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExtension.real.pow (g * (FieldInterpretation.real.sin (e + f * t))⁻¹) p = W at n1 ⊢
  field_simp

/-- 4.1.2.3 #34: the prefactor `(g csc)ᵖ (g sin)ᵖ` is locally constant. -/
theorem rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting_holds_real : rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting.conditions
    rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting.body rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting.result
      rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_02_03Rule034CscPowerTimesTwoPowersOfLinearInSinRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨h1, hd⟩, h2⟩, h3⟩ := hF
  simp only [fc.csc_eq] at *
  have hn : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (g * FieldInterpretation.real.sin (e + f * x)) p := hd.mono
    fun x h => by simpa using Section04.real_powDefined_mul_inv h
  refine ⟨⟨⟨h2, h3⟩, hn, hn.mono fun x h => Or.inl (A.ne_zero _ _ h)⟩, fun Φ h =>
    ⟨⟨⟨h1, hd⟩, hn⟩, ?_⟩⟩
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (u := fun v => FieldInterpretation.real.sin (e + f * v))
    (hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul f).const_add e))
    hn.self_of_nhds hd.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (g * FieldInterpretation.real.sin _) p)] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have n1 := A.ne_zero _ _ hn.self_of_nhds
  generalize PowerExtension.real.pow (g * FieldInterpretation.real.sin (e + f * t)) p = W at n1 ⊢
  field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.3 #29: rewriting as another integral. -/
theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (csc : ∀ z, I.fnDefined .csc z → I.sin z ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.conditions
      rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.body
      rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.result rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨⟨k, hk⟩, hg1, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hb1, hb4⟩, hb2, hb3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := hb2.mono fun x h => csc _ h
  have e1 (z : 𝕜) (h : I.sin z ≠ 0) :
      c + d * I.fn .csc z = (d + c * I.sin z) * (I.sin z)⁻¹ := by
    rw [tri.2.2.1]
    field_simp
    ring
  have hb1k := hb1.mono fun x h => K.defined_add_int (-k) h
  push_cast at hb1k
  refine ⟨⟨⟨hb1k, hb4⟩, (hb3.and hs).mono fun x h => K.int_defined _ k
    (left_ne_zero_of_mul (e1 _ h.2 ▸ K.ne_zero _ _ h.1))⟩, fun Φ h1 => ⟨hg1, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hs0 := hs.self_of_nhds
  have hb0 := K.ne_zero _ _ hb1.self_of_nhds
  have hg0 := left_ne_zero_of_mul hb0
  have h2 := K.pow_add_int _ p (-k) hb0
  push_cast at h2
  rw [e1 _ hs0, h2]
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_neg]
  have h3 := zpow_ne_zero k hg0
  have h4 := zpow_ne_zero k hs0
  field_simp

theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_real : rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_quotients Toolkit.real_sin_ne_zero_of_csc_defined

theorem rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_off_all_cuts : rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_02_03Rule029SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_quotients Toolkit.complex_sin_ne_zero_of_csc_defined

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate : CalculusRule := { rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting with
  id := rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "n")) (.nint (.var "p")), .or (.int (.var "n")) (.gt (.var "g")
      (.int 0))] }

theorem rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.conditions rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.body
        rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.result rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate, rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "p" = p, env "a" = a, env "b" = b,
      env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨⟨H1, H2⟩, H3, H4⟩ := hF
  have hl1 : P.powDefined (g * I.sin (e + f * x)) n := Mo.powDefined_of_powDefined_not_int L.pow H1 Ho1
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination g * h)
  have hn3 : g ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (e + f * x) * h)
  have hm1 : PowerHasValue P (g * I.sin (e + f * x)) n (P.pow (g * I.sin (e + f * x)) n) :=
      (PowerHasValue.of hl1).congr (by
      have hz0 : I.sin (e + f * x) ≠ 0 := hn1; have hz1 : g ≠ 0 := hn3; first | ring1 |
        (field_simp <;> ring))
  have hn5 : 1 / g ≠ 0 := by
    rw [show 1 / g = (1) / (g) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn3)
  have hc1 : PowerHasValue P (1 / g) n _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / g) hn5 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hn7 : c * I.sin (e + f * x) + d ≠ 0 := fun h => (fun h : (d) + (c) * I.sin
      (e + f * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := c) (b := d) (u := e + f * x) hn1
      (L.pow.ne_zero _ _ H4)) (by linear_combination h)) (by linear_combination h)
  have hm2 : PowerHasValue P (d + c * I.sin (e + f * x)) n (P.pow (g * I.sin (e + f * x)) n * (P.pow
      (c + d * I.fn .csc (e + f * x)) n * P.pow (1 / g) n)) := (Mo.mul (PowerHasValue.of hm1.1) (Mo.mul
      (PowerHasValue.of H4) hc1)).congr (by
      have hz0 : c * I.sin (e + f * x) + d ≠ 0 := hn7; have hz1 : I.sin (e + f * x) ≠ 0 :=
        hn1; have hz2 : g ≠ 0 := hn3; simp only [L.fn.csc_eq]; first | ring1 |
        (field_simp <;> ring))
  have hp1 := L.shift (v := d + c * I.sin (e + f * x)) (e := n) (r := P.pow (g * I.sin
      (e + f * x)) n * (P.pow (c + d * I.fn .csc (e + f * x)) n * P.pow (1 / g) n)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := g * I.sin (e + f * x)) (e := n + -1) (r := P.pow (g * I.sin
      (e + f * x)) n * (g * I.sin (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.fn .csc (e + f * x)) (e := n + -1) (r := P.pow
      (c + d * I.fn .csc (e + f * x)) n * (c + d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := d + c * I.sin (e + f * x)) (e := n + -1) (r := P.pow (g * I.sin
      (e + f * x)) n * (P.pow (c + d * I.fn .csc (e + f * x)) n * P.pow (1 / g) n) * (d + c * I.sin
      (e + f * x))⁻¹) 1 (-1) hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := g * I.sin (e + f * x)) (e := p + -1 * n) (r := P.pow (g * I.sin
      (e + f * x)) p * (P.pow (g * I.sin (e + f * x)) n)⁻¹) 1 (-1) 0 H1 hm1.1
      rfl (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨⟨hp5.1, H2⟩, hp1.1⟩, ⟨⟨⟨hm1.1, H3, H4⟩, hp1.1, mul_ne_zero ((L.pow_ne hl1)) (mul_ne_zero
      ((L.pow_ne H4)) ((L.pow_ne hc1.1)))⟩, fun _ => FunctionHasDerivativeAt.csc L.fn H3 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(I.fn .csc (e + f * x) * d * f * n * ψ)) / (P.pow (1 / g) n *
      (c + I.fn .csc (e + f * x) * d))) (L.fn.cot_csc (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(I.cos (e + f * x) * I.fn .csc (e + f * x) * d * f * n * ψ *
      (c * I.fn .csc (e + f * x) * I.sin (e + f * x) + c + I.fn .csc (e + f * x) * d))) / (P.pow
      (1 / g) n * I.sin (e + f * x) * (c + I.fn .csc (e + f * x) * d) * (c * I.sin
      (e + f * x) + d))) (L.fn.sin_csc (e + f * x)) ?_
  have hc2 : PowerHasValue P (1 / g) n _ := Mo.powerHasValue_const_mul_sq Ho2 (1 / g) hn5 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn3
  have hm3 : PowerHasValue P (1 / g) n (P.pow (1 / g) n) := hc2.congr (by
      have hz0 : g ≠ 0 := hn3; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := 1 / g) (e := n) (r := P.pow (1 / g) n) 1 0 hm3.1 rfl
      (by push_cast; ring) (by
          rw [hm3.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (1 / g) n ≠ 0 := (L.pow_ne hc1.1)
  have hx2 : P.pow (c + d * I.fn .csc (e + f * x)) n ≠ 0 := (L.pow_ne H4)
  have hx3 : P.pow (g * I.sin (e + f * x)) n ≠ 0 := (L.pow_ne hl1)
  have hx4 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H3)
  have hx5 : c + d * I.fn .csc (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn12 : d + c * I.sin (e + f * x) ≠ 0 := fun h => (fun h : (d) + (c) * I.sin
      (e + f * x) = 0 => (L.fn.add_mul_sin_ne_zero_of_csc (a := c) (b := d) (u := e + f * x) hn1
      (L.pow.ne_zero _ _ H4)) (by linear_combination h)) (by linear_combination h)
  rw [show c + I.fn .csc (e + f * x) * d = c + d * I.fn .csc (e + f * x) by ring]
  rw [show c * I.sin (e + f * x) + d = d + c * I.sin (e + f * x) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.fn .csc (e + f * x) = X2 at *
  generalize P.pow (g * X1) p = X3 at *
  generalize P.pow (a + b * X1) m = X4 at *
  generalize P.pow (c + d * X2) n = X5 at *
  generalize P.pow (g * X1) n = X6 at *
  generalize P.pow (1 / g) n = X7 at *
  generalize I.cos (e + f * x) = X8 at *
  generalize I.fn .cot (e + f * x) = X9 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : d + c * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_real : rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_02_03Rule032SinPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.conditions rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.body rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.result rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨⟨H10, H11⟩, H12⟩, H13, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H1)
      (by push_cast; ring) (rfl)
  have hx1 : I.sin (e + f * x) ≠ 0 := (L.fn.csc_ne _ H10)
  have hz1 : g ^ (-k1) = (g ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hb1 : (g * (I.sin (e + f * x))⁻¹) ^ (-k1) = (g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1 := by
    rw [show g * (I.sin (e + f * x))⁻¹ = g * I.sin (e + f * x) ^ (-1 : ℤ) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul (I.sin
          (e + f * x)), show (-1 : ℤ) * (-k1) = k1 by ring, hz1]
  have hp3 := L.shift (v := g * (I.sin (e + f * x))⁻¹) (e := p + -1 * (k1 : 𝕜)) (r := P.pow (g *
      (I.sin (e + f * x))⁻¹) p * ((g ^ k1)⁻¹ * I.sin (e + f * x) ^ k1)) 1 (-k1) H11 rfl
      (by push_cast; ring) (by
          rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hn1 : b + a * (I.sin (e + f * x))⁻¹ ≠ 0 := by
    rw [show b + a * (I.sin (e + f * x))⁻¹ = ((a + b * I.sin (e + f * x))) / (I.sin (e + f * x)) by
        (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring)]
    exact div_ne_zero ((L.pow.ne_zero _ _ H12)) ((L.fn.csc_ne _ H10))
  have hz2 : I.sin (e + f * x) ^ (-k1) = (I.sin (e + f * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.fn.csc_ne _ H10) (-1) 0 (by ring) (by
      simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
        mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := b + a * (I.sin (e + f * x))⁻¹) (e := (k1 : 𝕜)) (r := (a + b * I.sin
      (e + f * x)) ^ k1 * (I.sin (e + f * x) ^ k1)⁻¹) k1 (hn1)
      (by push_cast; ring) (by
      rw [show b + a * (I.sin (e + f * x))⁻¹ = (a + b * I.sin (e + f * x)) * I.sin (e + f * x) ^
          (-1 : ℤ) by
          (generalize I.sin (e + f * x) = X1 at *; field_simp <;> ring), mul_zpow, ← zpow_mul
            (I.sin (e + f * x)), show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  refine ⟨⟨⟨⟨H13, hp3.1⟩, H13, hp4.1⟩, H13, H14⟩, hp2.1, ?_⟩
  have hx2 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx3 : I.sin (e + f * x) ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.fn.csc_ne _ H10))
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (g * X1⁻¹) p = X2 at *
  generalize P.pow (c + d * X1⁻¹) n = X3 at *
  generalize (a + b * X1) ^ k1 = X4 at *
  generalize g ^ k1 = X5 at *
  generalize X1 ^ k1 = X6 at *
  field_simp <;> ring

theorem rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_real : rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real := rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_03Rule035CscPowerTimesPowerOfLinearInSinTimesPowerOfLinearInCscRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi
