module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.WeightedRecurrence
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules028To037WithPowersOfLinearAndQuadraticBinomial
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : env "m"=env "n" := by
    have H := (guards (.eq (.var "m") (.var "n")) (by simp [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting])).2.2
    simpa [eval] using H
  have E1 : ((env "d"*env "e")+(env "c"*env "f"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int (0))) (by simp [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting])).2.2
    simpa [eval] using H
  rcases hn : I.toInt? (env "n") with _|jn
  · have H := source.self_of_nhds
    normalise [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,E0,hn] at H
  have vn := (I.toInt?_eq _ _).1 hn
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,E0,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "c"*env "e")+(env "d"*env "f"*(z^2)))=(env "c"+(env "d"*z))*(env "e"+(env "f"*z)) := by
    linear_combination -z*E1
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4] at hz
    normalise [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting,Defined,eval,E0,hn,hp,i2,i3,i4,factor,mul_zpow]

theorem rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.Holds .real := rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex_integer_exponents : rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.Holds .complex := rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

variable [CharZero K]

end

section

open OSR OSR.Calculus Filter Topology

open Lean.Parser.Tactic

local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])
set_option maxHeartbeats 1000000
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

end

section

open OSR OSR.Calculus OSR.Toolkit

open Lean.Parser.Tactic

local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_weightedRecurrenceStep_real  :
    WeightedRecurrenceStep FieldInterpretation.real rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals[0].2 _root_.OSR.Toolkit.eOverGPowerM := by
  intro env gs z w source
  have im : intValue? (-1:ℝ)=some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by simp)
  have i2 : intValue? (2:ℝ)=some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ)=some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have rel := gs rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions[0] (by exact List.getElem_mem ..)
  project [rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,Condition.Holds] at rel
  have ratioPos := gs rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions[1] (by exact List.getElem_mem ..)
  project [rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,Condition.Holds] at ratioPos
  rcases hm : intValue? (env "m") with _|jm
  · project [rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm] at source
  have vm := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _|jn
  · project [rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn] at source
  have vn := (intValue?_eq_some_iff _ _).1 hn
  rcases hp : intValue? (env "p") with _|jp
  · project [rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn,hp] at source
  have vp := (intValue?_eq_some_iff _ _).1 hp
  have summn : intValue? ((env "m")+(env "n"))=some (jm+jn) := (intValue?_eq_some_iff _ _).2 (by rw [vm,vn];push_cast;ring)
  project [rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting,assignmentWithUAndX,Defined,eval,im,i2,i1,FieldInterpretation.real,_root_.OSR.Toolkit.eOverGPowerM,hm,hn,hp,summn] at source ⊢
  have hg : env "g"≠0 := by grind
  have he : env "e"≠0 := left_ne_zero_of_mul (ne_of_gt ratioPos.2)
  have fac := linear_eq_ratio_mul_linear (env "f") (env "g") (env "d") (env "e") z hg (by linear_combination -rel)
  have first (neg : jm<0) : env "f"+env "g"*z≠0 := by
    have h : env "d"+env "e"*z≠0 := by grind
    rw [fac] at h
    exact right_ne_zero_of_mul h
  obtain ⟨dom,val⟩ := zpow_add_with_base_ne_zero (env "f"+env "g"*z) jm jn first (by grind)
  rw [fac,mul_zpow,val]
  grind

theorem rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real_integer_exponents : rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.Holds .real := scaled_rewriting_holds_of_weighted_recurrence (C:=_root_.OSR.Toolkit.eOverGPowerM) (by decide) (rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_weightedRecurrenceStep_real)

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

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

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm _root_.OSR.Rubi.rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A positive constant factor comes out of a power. -/
theorem Section01_01_02_09.real_pow_pos_mul (r z p : ℝ) (hr : FieldInterpretation.real.lt 0 r)
    (h : PowerExtension.real.powDefined (r * z) p) : PowerExtension.real.powDefined z p ∧
      PowerExtension.real.pow (r * z) p = PowerExtension.real.pow r p * PowerExtension.real.pow z p ∧
      PowerExtension.real.powDefined r⁻¹ (-p) ∧ PowerExtension.real.pow r⁻¹ (-p) = PowerExtension.real.pow r p := by
  simp only [FieldInterpretation.real] at hr
  refine ⟨?_, ?_, Or.inl (inv_pos.2 hr), ?_⟩
  · rcases h with h | ⟨h0, k, hk⟩
    · exact Or.inl (pos_of_mul_pos_right h hr.le)
    · exact Or.inr ⟨right_ne_zero_of_mul h0, k, hk⟩
  · rcases h with h | ⟨h0, k, rfl⟩
    · exact Real.mul_rpow hr.le (pos_of_mul_pos_right h hr.le).le
    · simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]
  · change r⁻¹ ^ (-p) = r ^ p
    rw [Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

theorem Section01_01_02_09.complex_pow_pos_mul (r z p : ℂ) (hr : FieldInterpretation.complex.lt 0 r)
    (h : PowerExtension.complex.powDefined (r * z) p) : PowerExtension.complex.powDefined z p ∧
      PowerExtension.complex.pow (r * z) p = PowerExtension.complex.pow r p * PowerExtension.complex.pow z p ∧
      PowerExtension.complex.powDefined r⁻¹ (-p) ∧
      PowerExtension.complex.pow r⁻¹ (-p) = PowerExtension.complex.pow r p := by
  obtain ⟨r, hr', rfl⟩ : ∃ s : ℝ, 0 < s ∧ r = s := ⟨r.re, hr.2.2, Complex.ext rfl hr.2.1⟩
  have hz := right_ne_zero_of_mul (PowerDerivativeLaws.complex.ne_zero _ _ h)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr'.ne'
  have hs : (r : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hr')
  refine ⟨?_, ?_, Or.inl (by rw [← Complex.ofReal_inv]; exact Or.inl (by simpa using hr')), ?_⟩
  · rcases h with h | ⟨-, k, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr', hr'.ne'] using h
    · exact Or.inr ⟨hz, k, hk⟩
  · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr' hz, ← Complex.exp_add,
      Complex.ofReal_log hr'.le]
    ring_nf
  · change ((r : ℂ)⁻¹) ^ (-p) = (r : ℂ) ^ p
    rw [Complex.inv_cpow _ _ (Complex.mem_slitPlane_iff_arg.1 hs).1, Complex.cpow_neg, inv_inv]

theorem Section01_01_02_09.real_powDefined_of_pos (r p : ℝ) (h : FieldInterpretation.real.lt 0 r) :
    PowerExtension.real.powDefined r p := Or.inl h

theorem Section01_01_02_09.complex_powDefined_of_pos (r p : ℂ) (h : FieldInterpretation.complex.lt 0 r) :
    PowerExtension.complex.powDefined r p := Or.inl (Or.inl h.2.2)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_09Rule006TwoLinearPowersTimesQuadraticBinomialClosedForm _root_.OSR.Rubi.rubi01_01_02_09Rule026LinearPowerTimesLinearSquaredTimesQuadraticBinomialPowerClosedForm
  _root_.OSR.Rubi.rubi01_01_02_09Rule029LinearPowerTimesQuadraticBinomialPowerOverLinearRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.9 #3: `d + e x = (e / g) (f + g x)` when `e f = d g` and `e / g > 0`. -/
theorem rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (posMul : ∀ r z p : 𝕜, I.lt 0 r → P.powDefined (r * z) p → P.powDefined z p ∧
      P.pow (r * z) p = P.pow r p * P.pow z p ∧ P.powDefined r⁻¹ (-p) ∧
        P.pow r⁻¹ (-p) = P.pow r p)
    (posDefined : ∀ r p : 𝕜, I.lt 0 r → P.powDefined r p) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
      rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hg, hr⟩ := hcs
  have hg := K.ne_zero_of_ne_zero_or_powDefined_neg_one hg
  obtain ⟨⟨hL, hM⟩, hA⟩ := hF
  have hs (x : 𝕜) : d + e * x = e * g⁻¹ * (f + g * x) := by
    field_simp
    linear_combination -hrel
  have hp (x : 𝕜) (h : P.powDefined (d + e * x) m) := posMul _ _ _ hr (hs x ▸ h)
  have hc (x : 𝕜) (h₁ : P.powDefined (d + e * x) m) (h₂ : P.powDefined (f + g * x) n) := by
    simpa using combine _ m n 1 (hp x h₁).1 h₂
  refine ⟨⟨(hL.and hM).mono fun x h => (hc x h.1 h.2).1, hA⟩, fun Φ h1 =>
    ⟨⟨Or.inl hg, posDefined _ _ hr⟩, ?_⟩⟩
  convert h1.const_mul (P.pow (e * g⁻¹) m) using 1
  rw [(hc t hL.self_of_nhds hM.self_of_nhds).2, hs, (hp t hL.self_of_nhds).2.1]
  ring

theorem rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_pow_add_mul_intCast Section01_01_02_09.real_pow_pos_mul Section01_01_02_09.real_powDefined_of_pos

theorem rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule003TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_pow_add_mul_intCast Section01_01_02_09.complex_pow_pos_mul Section01_01_02_09.complex_powDefined_of_pos

omit [CharZero 𝕜] in
/-- 1.1.2.9 #5: `(c + d x)^m (e + f x)^m = (c e + d f x^2)^m` when `d e + c f = 0`. -/
theorem rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
      rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨rfl, hrel, h1, h2⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hA⟩ := hF
  have hs (x : 𝕜) : c * e + d * f * x ^ 2 = (c + d * x) * (e + f * x) := by
    linear_combination -x * hrel
  have hp (x : 𝕜) := product c e d f x m h1 h2 (by linear_combination hrel)
  simp only [hs]
  refine ⟨⟨(hL.and hM).mono fun x h => (hp x h.1 h.2).1, hA⟩, fun Φ h3 => ?_⟩
  rwa [(hp t hL.self_of_nhds hM.self_of_nhds).2] at h3

theorem rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_mul_pow_of_opposite_linears

theorem rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_mul_pow_of_opposite_linears

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting.conditions rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting.result rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n,
      env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, -, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hc_1 : (∃ k : ℤ, p = k) ∨ (I.lt 0 (-(b * c) / d ^ 2) ∧ I.lt 0 c) := by
    rcases Ho1 with h | hHo1
    · exact Or.inl h
    rcases Ho2 with h | hHo2
    · exact Or.inl h
    refine Or.inr ⟨?_, ?_⟩
    · rw [show -(b * c) / d ^ 2 = (-(b * c ^ 2) / d ^ 2) * c⁻¹ by (field_simp)]
      exact (L.lt_mul _ _ hHo1 (L.lt_inv _ hHo2))
    · exact hHo2
  have hj1 := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x) (-(b
      * c) / d ^ 2) c p hc_1 (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H12)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H12, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H12)]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := m + p) (r := P.pow (c + d * x) m * P.pow (c + d
      * x) p) 1 1 0 H10 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp2.1, H11⟩, ⟨H1, H2⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi
