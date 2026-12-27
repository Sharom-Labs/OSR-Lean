module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.InverseHyperbolicSamples
public import OSR.Toolkit.InverseHyperbolicSine
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate` used for other variants. -/
def rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy with
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m")) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.pow (.var "d") (.var "p"))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int (-1)))) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))] }

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "coeffGuard" : tactic => `(tactic| (repeat' apply And.intro) <;> underGuard)
local macro "reduceDerivative" : tactic =>
  `(tactic| simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right, Pi.mul_apply])
local macro "nearGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega |
    (intro hh; first | assumption | (exfalso; omega)) | (solve | linarith) | skip)

set_option maxHeartbeats 1600000 in
theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.Holds .real := by
  refine reduction_holds_real_of_hasDerivAt rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.result) ((rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.integrals[0]!).2)
    (leftFactorOfRightSummandOrOne rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have hB (w:ℝ) : 0 < 1+(env "c")^2*w^2 := by positivity
  have hsr := (Real.sqrt_pos.2 (hB t)).ne'
  have hsq := Real.sq_sqrt (hB t).le
  have hdV : HasDerivAt (fun w => env "a"+env "b"*Real.arsinh (env "c"*w))
      (env "b"*env "c"*(Real.sqrt (1+(env "c")^2*t^2))⁻¹) t := by
    apply (((((RealDerivatives.hasStrictDerivAt_arsinh _).hasDerivAt.comp t (hasDerivAt_real_const_mul_id (env "c") t)).const_mul _).const_add _)).congr_deriv
    rw [mul_pow]
    ring
  have hnneg : kn < -1 := by exact_mod_cast g1
  have rel : (km:ℝ) = -2*(kp:ℝ)-1 := by linarith only [g2]
  have imrel : km = -2*kp-1 := by exact_mod_cast rel
  have he : env "e" = ((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = env "d"*(1+(env "c")^2*t^2) := by rw [he]; ring
  have hw := hF.self_of_nhds
  invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  have domv : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*t)) ≠ 0 := by assumption
  have domd : kp<0 → env "d"≠0 := by intro hi hz; apply domq hi; rw [fact,hz,zero_mul]
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF] with w hw
    invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sb := hB w
    have hsf := (Real.sqrt_pos.mpr sb).ne'
    have sbne := sb.ne'
    have sble := sb.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmpred : km-1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have below : km<1 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have vn : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*w))≠0 := by assumption
    have vs : kn+1<0 → (env "a"+env "b"*Real.arsinh (env "c"*w))≠0 := fun hh => vn (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    have hq := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t) kp domq
    have hr := (Toolkit.hasDerivAt_real_even_quadratic 1 ((env "c")^2) t).sqrt (hB t).ne'
    have hv := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero hdV (kn+1) (by intro hh; exact domv (by omega))
    have hz := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (hasDerivAt_real_const_mul_id (env "f") t) km domz
    apply ((((hz.mul hr).mul hq).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [real_zpow_add_one_of_neg_imp_ne_zero domv, zpow_eq_zpow_pred_mul_self (x:=(env "f"*t)) (k:=km) (by intro h; exact domz (by omega))]
    rw [fact]
    simp only [mul_zpow]
    rw [zpow_eq_zpow_pred_mul_self (x:=(1+(env "c")^2*t^2)) (k:=kp) (fun _ => (hB t).ne')]
    generalize (1+(env "c")^2*t^2)^(kp-1)=P
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^kn=U
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))=V
    generalize (env "f"*t)^(km-1)=M
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at hsr hsq ⊢
    rw [he]
    by_cases hpzero : kp=0
    · subst kp
      simp at rel ⊢
      rw [rel]
      field_simp [*]
      ring_nf
      simp only [hsq]
      ring
    · rw [zpow_eq_zpow_pred_mul_self (x:=env "d") (k:=kp) (fun h => domd (by omega))]
      generalize (env "d")^(kp-1)=D
      field_simp [*]
      rw [rel]
      ring_nf
      simp only [hsq]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy_applies_somewhere_real : Section07_01_04.RealRuleAppliesAtTwo rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy (Section07_01_04.inverseHyperbolicSampleAssignment (-1) (-2) (1)) := by
  constructor
  · intro c hc
    simp only [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> envNorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    have ha : 0 ≤ Real.arsinh w := Real.arsinh_nonneg_iff.mpr (by linarith)
    envNorm [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]
    all_goals sampleBounds

/-- `rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate`, stated through its shared definition. -/
def rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate : CalculusRule := rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy

/-- counterexample: Residual I1 uses a non-integer exponent at an admissible input. -/
theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_not_holds_real_integer_exponents : ¬ rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.Holds .real := by
  show ¬ rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.Holds .real
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.conditions rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.body rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.result rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy.integrals
  have w := rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy_applies_somewhere_real
  apply not_reductionHolds_of_residual_integrand_undefined _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected : CalculusRule := { rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate with
  id := "integration.rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected"
  provenance := { rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected_holds_real_integer_exponents : rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.Holds .real := rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.4 #15: lowering `m` by 1 and raising `n` by 1. -/
theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.conditions
      rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.body rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.result
      rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected, rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrectedTemplate,
    rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hl1, he2, ⟨hn1, hn2⟩, hn3⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbw6 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c ^ 2 * x ^ 2) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw60 := K.ne_zero _ _ hbw6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c ^ 2 * x ^ 2) (p + (-1)) :=
    hbw6.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined d p ∧
      P.pow (d + c ^ 2 * d * t ^ 2) p =
        P.pow d p * P.pow (1 + c ^ 2 * t ^ 2) p := by
    have h := hbb.self_of_nhds
    rw [show d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2)
    (ic.root _ hbcr4.self_of_nhds hbcs4u0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbc.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (1 + c ^ 2 * t ^ 2) (p + (-1)) = P.pow (1 + c ^ 2 * t ^ 2) p /
    (1 + c ^ 2 * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbw60 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbw60)).symm
  have hp3 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbw6 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize P.pow (1 + c ^ 2 * t ^ 2) (p + (-1)) = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W4 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z1 at *
  generalize P.pow (1 + c ^ 2 * t ^ 2) p = W5 at *
  generalize P.pow (f * t) (m + (-1)) = W6 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (f * t) m = W7 at *
  generalize P.pow d p = W8 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  generalize hz7 : 1 + c ^ 2 * t ^ 2 = z7 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4 hz7
  grind

theorem rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected_holds_real : rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi07_01_04Rule017XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReductionListCopyNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real RootDefinedPowerLaws.real RootOfProductLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
