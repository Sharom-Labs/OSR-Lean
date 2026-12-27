module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules039To043OfSqrtOfLinearInSin
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.WithExt
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IsolatedCutPoints
import OSR.Toolkit.PiecewiseLinearRoots
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.VariesQuadratic
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.body (rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.integrals[0]!).2 (rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[0]! ∈ rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g0
  have g1 := hc _ (show rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[1]! ∈ rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have g2 := hc _ (show rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[2]! ∈ rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g2
  have g3 := hc _ (show rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[3]! ∈ rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  change f≠0 at g3
  let θ := e+f*t
  let P := linearInSineValue a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g1; linarith
  have sn : S≠0 := pt.1.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  let U := bTimesCosineOverSqrtOfLinearInSineValue a b θ
  obtain ⟨uu,du⟩ := hasDerivAt_cosine_over_sqrt_linear_in_sine (e:=e) (f:=f) (t:=t) hab hp
  change U^2=a-b*Real.sin θ at uu
  let Q := linearInSineValue c d θ
  have qn : Q≠0 := pt.2
  have bn : b≠0 := by
    intro hz
    apply g0
    change b*c+ -(a*d)=0
    have az : a=0 := by nlinarith [hab]
    simp [hz,az]
  let H (u : ℝ) := b*c+a*d+ -(d*u^2)
  have idH : H U=b*Q := by dsimp only [H,Q,linearInSineValue]; rw [uu]; ring
  have hn : H U≠0 := by rw [idH]; exact mul_ne_zero bn qn
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,hF.1,hu,_,du,?_⟩
  change P*S⁻¹*Q⁻¹= -(2*b*f⁻¹*(H U)⁻¹*(-(f*S/2)))
  rw [idH,← sq]
  field_simp [g3,sn,bn,qn]

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common Filter Topology

private theorem hasDerivAt_arctan_sine_sum {𝕜 : Type} [RCLike 𝕜] {sn cs T : 𝕜 → 𝕜} (hs : ∀ z, HasDerivAt sn (cs z) z)
    (hc : ∀ z, HasDerivAt cs (-sn z) z) (h1 : ∀ z, sn z ^ 2 + cs z ^ 2 = 1) {a b c d s t : 𝕜}
    (hq : s ^ 2 = a ^ 2 - b ^ 2) (s0 : s ≠ 0) (d0 : d ≠ 0) (A0 : a + s ≠ 0)
    (D0 : a + s + b * sn (c + d * t) ≠ 0) (B0 : a + b * sn (c + d * t) ≠ 0)
    (hT : HasDerivAt T (1 + (b * cs (c + d * t) * (a + s + b * sn (c + d * t))⁻¹) ^ 2)⁻¹
      (b * cs (c + d * t) * (a + s + b * sn (c + d * t))⁻¹)) :
    HasDerivAt (fun v => v * s⁻¹ + 2 * (d * s)⁻¹ * T (b * cs (c + d * v) * (a + s + b * sn (c + d * v))⁻¹))
      (a + b * sn (c + d * t))⁻¹ t := by
  have hl : HasDerivAt (fun v : 𝕜 => c + d * v) d t := (((hasDerivAt_id' t).const_mul d).const_add c).congr_deriv (mul_one d)
  have hS := (hs (c + d * t)).comp t hl
  have hC := (hc (c + d * t)).comp t hl
  have hw := (hC.const_mul b).mul (((hS.const_mul b).const_add (a + s)).fun_inv D0)
  have hT' := HasDerivAt.comp t (h := fun v => b * cs (c + d * v) * (a + s + b * sn (c + d * v))⁻¹) hT hw
  refine (((hasDerivAt_id' t).mul_const s⁻¹).add (hT'.const_mul (2 * (d * s)⁻¹))).congr_deriv ?_
  have h := h1 (c + d * t)
  simp only [Function.comp_apply]
  generalize sn (c + d * t) = S at *
  generalize cs (c + d * t) = C at *
  have e : 1 + (b * C * (a + s + b * S)⁻¹) ^ 2 = 2 * (a + s) * (a + b * S) * ((a + s + b * S) ^ 2)⁻¹ := by
    field_simp
    linear_combination b ^ 2 * h + hq
  rw [e]
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  linear_combination (norm := (field_simp; ring)) (-b ^ 2 / (s * (a + s) * (a + b * S))) * h - (1 / (s * (a + s) * (a + b * S))) * hq

/-- Instance: `a = 2`, `b = d = 1`, and `c = 0`, near `x = 0`. -/
theorem rubi04_01_01_01Rule027OneOverLinearInSinClosedForm_holds_real : rubi04_01_01_01Rule027OneOverLinearInSinClosedForm.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule027OneOverLinearInSinClosedForm.conditions rubi04_01_01_01Rule027OneOverLinearInSinClosedForm.body rubi04_01_01_01Rule027OneOverLinearInSinClosedForm.result
  intro env hcs t _
  have K := PowerDerivativeLaws.real
  have L := InterpretationLaws.real
  simp [rubi04_01_01_01Rule027OneOverLinearInSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hp, ha, b0, d0⟩ := hcs
  change 0 < a ^ 2 + -b ^ 2 at hp
  have hr : FieldInterpretation.real.rootDefined (a ^ 2 + -b ^ 2) 2 := (L.root_of_pos _ (show (0 : ℝ) < a ^ 2 + -b ^ 2 by linarith)).1
  have hsn : 0 ≤ FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 := Real.sqrt_nonneg _
  have hq : FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 ^ 2 = a ^ 2 - b ^ 2 := by rw [L.root_sq _ hr]; ring
  have r0 : a ^ 2 + -b ^ 2 ≠ 0 := fun h => by linarith
  generalize FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 = s at *
  have s0 : s ≠ 0 := fun h => r0 (by rw [h] at hq; linear_combination -hq)
  have A0 : a + s ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (show b ^ 2 = 0 by linear_combination (a - s) * h + hq))
  have hsAbs : ∀ v, |b * Real.sin (c + d * v)| < |a| := fun v => by
    have h1 := Real.sin_sq_le_one (c + d * v)
    exact sq_lt_sq.1 (by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h1)])
  have hD : ∀ v, a + s + b * Real.sin (c + d * v) ≠ 0 := fun v => by
    have h2 := hsAbs v
    change 0 < a at ha
    rw [abs_of_pos ha, abs_lt] at h2; exact ne_of_gt (by linarith [h2.1])
  have B0 : a + b * Real.sin (c + d * t) ≠ 0 := fun h => by
    have habs := hsAbs t
    rwa [show b * Real.sin (c + d * t) = -a by linarith, abs_neg, lt_self_iff_false] at habs
  have key := (hasDerivAt_arctan_sine_sum Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq (s := s) (by linear_combination hq) s0 d0 A0 (hD t) B0 ((Real.hasDerivAt_arctan _).congr_deriv (by rw [one_div])))
  refine ⟨?_, (key.congr_of_eventuallyEq (.of_forall fun v => ?_))⟩
  · simpa [s0, d0, hD, FieldInterpretation.real] using hr
  · show _ = _
    simp only [FieldInterpretation.real]
    ring

/-- Instance: `a = -2`, `b = d = 1`, and `c = 0`, near `x = 0`. -/
theorem rubi04_01_01_01Rule028OneOverLinearInSinClosedForm_holds_real : rubi04_01_01_01Rule028OneOverLinearInSinClosedForm.HoldsForAllExponents .real := by
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule028OneOverLinearInSinClosedForm.conditions rubi04_01_01_01Rule028OneOverLinearInSinClosedForm.body rubi04_01_01_01Rule028OneOverLinearInSinClosedForm.result
  intro env hcs t _
  have K := PowerDerivativeLaws.real
  have L := InterpretationLaws.real
  simp [rubi04_01_01_01Rule028OneOverLinearInSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hp, ha, b0, d0⟩ := hcs
  change 0 < a ^ 2 + -b ^ 2 at hp
  have hr : FieldInterpretation.real.rootDefined (a ^ 2 + -b ^ 2) 2 := (L.root_of_pos _ (show (0 : ℝ) < a ^ 2 + -b ^ 2 by linarith)).1
  have hsn : 0 ≤ FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 := Real.sqrt_nonneg _
  have hq : FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 ^ 2 = a ^ 2 - b ^ 2 := by rw [L.root_sq _ hr]; ring
  have r0 : a ^ 2 + -b ^ 2 ≠ 0 := fun h => by linarith
  generalize FieldInterpretation.real.root (a ^ 2 + -b ^ 2) 2 = s at *
  have s0 : s ≠ 0 := fun h => r0 (by rw [h] at hq; linear_combination -hq)
  have A0 : a + -s ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (show b ^ 2 = 0 by linear_combination (a + s) * h + hq))
  have hsAbs : ∀ v, |b * Real.sin (c + d * v)| < |a| := fun v => by
    have h1 := Real.sin_sq_le_one (c + d * v)
    exact sq_lt_sq.1 (by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h1)])
  have hD : ∀ v, a + -s + b * Real.sin (c + d * v) ≠ 0 := fun v => by
    have h2 := hsAbs v
    change a < 0 at ha
    rw [abs_of_neg ha, abs_lt] at h2; exact ne_of_lt (by linarith [h2.2])
  have B0 : a + b * Real.sin (c + d * t) ≠ 0 := fun h => by
    have habs := hsAbs t
    rwa [show b * Real.sin (c + d * t) = -a by linarith, abs_neg, lt_self_iff_false] at habs
  have key := (hasDerivAt_arctan_sine_sum Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq (s := -s) (by linear_combination hq) (neg_ne_zero.2 s0) d0 A0 (hD t) B0 ((Real.hasDerivAt_arctan _).congr_deriv (by rw [one_div])))
  refine ⟨?_, (key.congr_of_eventuallyEq (.of_forall fun v => ?_))⟩
  · simpa [s0, d0, hD, FieldInterpretation.real] using hr
  · show _ = _
    simp only [FieldInterpretation.real]
    ring

set_option maxHeartbeats 900000 in
/-- The argument of that `arctan` varies. -/
private theorem varies_arctan_sine_sum {E : HeadInterpretation ℂ} {a b c d s t : ℂ} (d0 : d ≠ 0) (b0 : b ≠ 0) (A0 : a + s ≠ 0)
    (hD : ∀ᶠ v in 𝓝 t, a + s + b * Complex.sin (c + d * v) ≠ 0) :
    HasNonzeroDerivativeNear t fun v => 1 + (b * Complex.cos (c + d * v) *
      (a + s + b * Complex.sin (c + d * v))⁻¹) ^ 2 := by
  have L := InterpretationLaws.complexWithHeads E
  have hw : ∀ v : ℂ, a + s + b * Complex.sin (c + d * v) ≠ 0 →
      HasDerivAt (fun v => b * Complex.cos (c + d * v) *
        (a + s + b * Complex.sin (c + d * v))⁻¹)
        (-(d * b) * (b + (a + s) * Complex.sin (c + d * v)) *
          ((a + s + b * Complex.sin (c + d * v)) ^ 2)⁻¹) v := by
    intro v D0
    have hl : HasDerivAt (fun v : ℂ => c + d * v) d v := (((hasDerivAt_id' v).const_mul d).const_add c).congr_deriv (mul_one d)
    have hS := (Complex.hasDerivAt_sin (c + d * v)).comp v hl
    have hC := (Complex.hasDerivAt_cos (c + d * v)).comp v hl
    refine ((hC.const_mul b).mul (((hS.const_mul b).const_add (a + s)).fun_inv D0)).congr_deriv ?_
    have h := Complex.sin_sq_add_cos_sq (c + d * v)
    simp only [Function.comp_apply]
    change a + s + b * Complex.sin (c + d * v) ≠ 0 at D0
    generalize Complex.sin (c + d * v) = S at *
    generalize Complex.cos (c + d * v) = C at *
    linear_combination (norm := (field_simp; ring)) (-(d * b ^ 2) / (a + s + b * S) ^ 2) * h
  refine hasNonzeroDerivativeNear_one_add_sq ⟨fun v => -(d * b) * (b + (a + s) * Complex.sin (c + d * v)) * ((a + s + b * Complex.sin (c + d * v)) ^ 2)⁻¹, ?_⟩ (hD.mono fun v hv => (hw v hv).differentiableAt)
  filter_upwards [nhdsWithin_le_nhds hD, L.fn.eventually_add_mul_sin_linear_ne_zero b c A0 d0 t] with v hv h
  exact ⟨hw v hv, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero d0 b0)) h) (inv_ne_zero (pow_ne_zero 2 hv))⟩

/-- RUBI 4.1.1.1 #30, off the branch cuts of the arctangent -/
def rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts : CalculusRule := { rubi04_01_01_01Rule027OneOverLinearInSinClosedForm with
  id := "integration.rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.int 2)))]
  description := "RUBI 4.1.1.1 #30, off the branch cuts of the arctangent" }

noncomputable def rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.conditions rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env v => env "a" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 +
    env "b" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "c" + env "d" * v)) (fun env hc t _ => ?_) fun env hc t h0 hF e he => ?_
  · simp only [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts] at hc
    slope_values [rubi04_01_01_01Rule027OneOverLinearInSinClosedForm] at hc
    exact L.fn.eventually_add_mul_sin_linear_ne_zero _ _ (by tauto) (by tauto) t
  simp only [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts] at hc hF
  slope_values [rubi04_01_01_01Rule027OneOverLinearInSinClosedForm] at hc hF
  simp only [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by tauto
  have b0 : env "b" ≠ 0 := by tauto
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (env "a" ^ 2 + -1 * env "b" ^ 2) 2 := by
    have hp : 0 < (env "a" ^ 2 + -1 * env "b" ^ 2).re := by
      have := hc.1
      simp_all [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
    exact ⟨intValue?_ofNat 2, .inl (.inl hp)⟩
  have hq := L.root_sq _ hr
  have A0 : env "a" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 ≠ 0 := by
    intro hh
    apply b0
    suffices h : (env "b") ^ 2 = 0 from (pow_eq_zero_iff two_ne_zero).1 h
    linear_combination (env "a" - ((FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2)) * hh + hq
  have hD : ∀ᶠ v in 𝓝 t, env "a" + (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 +
      env "b" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "c" + env "d" * v) ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ h0
    change ContinuousAt (fun v : ℂ => _ + env "b" * Complex.sin (env "c" + env "d" * v)) t
    fun_prop
  exact ⟨hD.mono fun v hv => by
      slope_values [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts]
      simp_all,
    (varies_arctan_sine_sum (E := E) (s := (FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2) d0 b0 A0 hD).congr
      fun v => by slope_values [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts]; simp only [neg_mul, one_mul]; rfl⟩

set_option maxHeartbeats 600000 in
/-- Instance: `a = 2`, `b = d = 1`, `c = 0`, near `x = 0`. -/
theorem rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.heads rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp [rubi04_01_01_01Rule027OneOverLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_01Rule027OneOverLinearInSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hp', -, b0, d0⟩ := hcs
  have hp : 0 < (a ^ 2 + -b ^ 2).re := by
    simp only [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.zero_re] at hp'
    exact hp'.2.2
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a ^ 2 + -b ^ 2) 2 := ⟨intValue?_ofNat 2, .inl (.inl hp)⟩
  have hq : (FieldInterpretation.complex.withHeadInterpretation E).root (a ^ 2 + -b ^ 2) 2 ^ 2 = a ^ 2 - b ^ 2 := by rw [L.root_sq _ hr]; ring
  have r0 : a ^ 2 + -b ^ 2 ≠ 0 := fun h => by simp [h] at hp
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a ^ 2 + -b ^ 2) 2 = s at *
  have s0 : s ≠ 0 := fun h => r0 (by rw [h] at hq; linear_combination -hq)
  have A0 : a + s ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (show b ^ 2 = 0 by linear_combination (a - s) * h + hq))
  have hC1 : ∀ᶠ v in 𝓝 t, a + s + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * v) ≠ 0 ∧
      1 + (b * (FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * v) * (a + s + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * v))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hC.1.2, hC.2] with v h1 h2
    exact ⟨h1.elim id (L.pow.ne_zero _ _), by simpa using h2⟩
  have hD0 := hC1.mono fun v h => h.1
  have B0 : a + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * t) ≠ 0 := by
    exact hF.self_of_nhds.elim id (L.pow.ne_zero _ _)
  let z := b * Complex.cos (c + d * t) * (a + s + b * Complex.sin (c + d * t))⁻¹
  have hZ : 1 + 1 * z ^ 2 ∈ Complex.slitPlane := by
    rw [one_mul]
    exact hC1.self_of_nhds.2
  have D := (arctanDefined_and_hasDerivAt_complex E hZ).2
  rw [one_mul] at D
  have key := (hasDerivAt_arctan_sine_sum L.fn.sin L.fn.cos L.fn.sq (s := s) (by linear_combination hq) s0 d0 A0 hD0.self_of_nhds B0 D)
  refine ⟨?_, (key.congr_of_eventuallyEq (.of_forall fun v => ?_))⟩
  · refine ⟨⟨hr, .inl s0⟩, ⟨hr, .inl ⟨d0, s0⟩⟩, ⟨hr, hC1.mono fun _ hv => .inl hv.1⟩, ?_⟩
    exact hC1.mono fun _ hv => hv.2
  · show _ = _
    simp only [mul_inv, inv_neg, mul_neg, neg_mul, mul_comm s⁻¹ d⁻¹]

/-- RUBI 4.1.1.1 #31, off the branch cuts of the arctangent -/
def rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts : CalculusRule := { rubi04_01_01_01Rule028OneOverLinearInSinClosedForm with
  id := "integration.rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 2)))) (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))) (.int 2)))]
  description := "RUBI 4.1.1.1 #31, off the branch cuts of the arctangent" }

noncomputable def rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

set_option maxHeartbeats 1000000 in
theorem rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.conditions rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases_away_from_isolated_zeros (fun env v => env "a" + -(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 +
    env "b" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "c" + env "d" * v)) (fun env hc t _ => ?_) fun env hc t h0 hF e he => ?_
  · simp only [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts] at hc
    slope_values [rubi04_01_01_01Rule028OneOverLinearInSinClosedForm] at hc
    exact L.fn.eventually_add_mul_sin_linear_ne_zero _ _ (by tauto) (by tauto) t
  simp only [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts] at hc hF
  slope_values [rubi04_01_01_01Rule028OneOverLinearInSinClosedForm] at hc hF
  simp only [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have d0 : env "d" ≠ 0 := by tauto
  have b0 : env "b" ≠ 0 := by tauto
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (env "a" ^ 2 + -1 * env "b" ^ 2) 2 := by
    have hp : 0 < (env "a" ^ 2 + -1 * env "b" ^ 2).re := by
      have := hc.1
      simp_all [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
    exact ⟨intValue?_ofNat 2, .inl (.inl hp)⟩
  have hq := L.root_sq _ hr
  have A0 : env "a" + -(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 ≠ 0 := by
    intro hh
    apply b0
    suffices h : (env "b") ^ 2 = 0 from (pow_eq_zero_iff two_ne_zero).1 h
    linear_combination (env "a" - (-(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2)) * hh + hq
  have hD : ∀ᶠ v in 𝓝 t, env "a" + -(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2 +
      env "b" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "c" + env "d" * v) ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ h0
    change ContinuousAt (fun v : ℂ => _ + env "b" * Complex.sin (env "c" + env "d" * v)) t
    fun_prop
  exact ⟨hD.mono fun v hv => by
      slope_values [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts]
      simp_all,
    (varies_arctan_sine_sum (E := E) (s := -(FieldInterpretation.complex.withHeadInterpretation E).root (env "a" ^ 2 + -1 * env "b" ^ 2) 2) d0 b0 A0 hD).congr
      fun v => by slope_values [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts]; simp only [neg_mul, one_mul]; rfl⟩

set_option maxHeartbeats 600000 in
/-- Instance: `a = −2`, `b = d = 1`, `c = 0`, near `x = 0`. -/
theorem rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.heads rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.heads], fun E hE => ⟨rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts_branch_cuts_thin_complex E, ?_⟩⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.body rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.offCutComplex) rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts.result
  intro env hcs t hF'
  have hF := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  clear hF'
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp [rubi04_01_01_01Rule028OneOverLinearInSinClosedFormAwayFromBranchCuts, rubi04_01_01_01Rule028OneOverLinearInSinClosedForm, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers, ConditionHoldsWithPowers, K.pow_neg_one, K.pow_two] at hcs hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hp', -, b0, d0⟩ := hcs
  have hp : 0 < (a ^ 2 + -b ^ 2).re := by
    simp only [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, Complex.zero_re] at hp'
    exact hp'.2.2
  have hr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (a ^ 2 + -b ^ 2) 2 := ⟨intValue?_ofNat 2, .inl (.inl hp)⟩
  have hq : (FieldInterpretation.complex.withHeadInterpretation E).root (a ^ 2 + -b ^ 2) 2 ^ 2 = a ^ 2 - b ^ 2 := by rw [L.root_sq _ hr]; ring
  have r0 : a ^ 2 + -b ^ 2 ≠ 0 := fun h => by simp [h] at hp
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (a ^ 2 + -b ^ 2) 2 = s at *
  have s0 : s ≠ 0 := fun h => r0 (by rw [h] at hq; linear_combination -hq)
  have A0 : a + -s ≠ 0 := fun h => b0 (pow_eq_zero_iff two_ne_zero |>.1 (show b ^ 2 = 0 by linear_combination (a + s) * h + hq))
  have hC1 : ∀ᶠ v in 𝓝 t, a + -s + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * v) ≠ 0 ∧
      1 + (b * (FieldInterpretation.complex.withHeadInterpretation E).cos (c + d * v) * (a + -s + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * v))⁻¹) ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hC.1.2, hC.2] with v h1 h2
    exact ⟨h1.elim id (L.pow.ne_zero _ _), by simpa using h2⟩
  have hD0 := hC1.mono fun v h => h.1
  have B0 : a + b * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * t) ≠ 0 := by
    exact hF.self_of_nhds.elim id (L.pow.ne_zero _ _)
  let z := b * Complex.cos (c + d * t) * (a + -s + b * Complex.sin (c + d * t))⁻¹
  have hZ : 1 + 1 * z ^ 2 ∈ Complex.slitPlane := by
    rw [one_mul]
    exact hC1.self_of_nhds.2
  have D := (arctanDefined_and_hasDerivAt_complex E hZ).2
  rw [one_mul] at D
  have key := (hasDerivAt_arctan_sine_sum L.fn.sin L.fn.cos L.fn.sq (s := -s) (by linear_combination hq) (neg_ne_zero.2 s0) d0 A0 hD0.self_of_nhds B0 D)
  refine ⟨?_, (key.congr_of_eventuallyEq (.of_forall fun v => ?_))⟩
  · refine ⟨⟨hr, .inl s0⟩, ⟨hr, .inl ⟨d0, s0⟩⟩, ⟨hr, hC1.mono fun _ hv => .inl hv.1⟩, ?_⟩
    exact hC1.mono fun _ hv => hv.2
  · show _ = _
    simp only [mul_inv, inv_neg, mul_neg, neg_mul, mul_comm s⁻¹ d⁻¹]

end OSR.Rubi
