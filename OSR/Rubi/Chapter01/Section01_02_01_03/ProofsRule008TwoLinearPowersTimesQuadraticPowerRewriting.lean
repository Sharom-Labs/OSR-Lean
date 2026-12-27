module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules001To024WithPowersOfLinearAndQuadratic
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02.Lemmas
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.body rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting])).2.2
    simpa [eval] using H
  have E1 : ((env "e"*env "f")+(env "d"*env "g"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int (0))) (by simp [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "d"*env "f")+(env "e"*env "g"*(z^2)))=(env "d"+(env "e"*z))*(env "f"+(env "g"*z)) := by
    linear_combination -z*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4] at hz
    normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_zpow]

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_real_integer_exponents : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.Holds .real := rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex_integer_exponents : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.Holds .complex := rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ d e f g m z : 𝕜, I.lt 0 d → I.lt 0 f → e * f + d * g = 0 →
      (¬∃ j : ℤ, m = j) → P.powDefined (d + e * z) m → P.powDefined (f + g * z) m →
      P.powDefined ((d + e * z) * (f + g * z)) m ∧
      P.pow ((d + e * z) * (f + g * z)) m = P.pow (d + e * z) m * P.pow (f + g * z) m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.conditions rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.body
      rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.result rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨rfl, hrel, hd, hf⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hQ⟩ := hF
  have factor (z : 𝕜) : d * f + e * g * z ^ 2 = (d + e * z) * (f + g * z) := by
    linear_combination -z * hrel
  have step (z : 𝕜) (h₁ : P.powDefined (d + e * z) m) (h₂ : P.powDefined (f + g * z) m) :
      P.powDefined (d * f + e * g * z ^ 2) m ∧
      P.pow (d * f + e * g * z ^ 2) m = P.pow (d + e * z) m * P.pow (f + g * z) m := by
    rw [factor]
    by_cases hi : ∃ j : ℤ, m = j
    · obtain ⟨j, rfl⟩ := hi
      have h₁₀ := K.ne_zero _ _ h₁
      have h₂₀ := K.ne_zero _ _ h₂
      have h₀ := mul_ne_zero h₁₀ h₂₀
      exact ⟨K.int_defined _ j h₀, by rw [K.pow_int _ j, K.pow_int _ j, K.pow_int _ j, mul_zpow]⟩
    · have hi' : ¬∃ j, I.toInt? m = some j := fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact combine d e f g m z (hd.resolve_left hi') (hf.resolve_left hi') hrel hi h₁ h₂
  refine ⟨⟨?_, hQ⟩, fun Φ h => ?_⟩
  · filter_upwards [hL, hM] with z h₁ h₂
    exact (step z h₁ h₂).1
  rwa [(step t hL.self_of_nhds hM.self_of_nhds).2] at h

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_real : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_02.real_pow_mul_of_opposite_slopes

theorem rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_complex : rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Rule008TwoLinearPowersTimesQuadraticPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_02.complex_pow_mul_of_opposite_slopes

end

end OSR.Rubi
