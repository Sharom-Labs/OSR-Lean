module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Toolkit.InverseHyperbolicCosine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Rubi.Chapter07.Section07_02_04.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

end

section
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate` used for other variants. -/
def rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy with
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d1") (.var "d2")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.var "d1") (.var "p"))) (.pow (.app2 .mul (.int (-1)) (.var "d2")) (.var "p"))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))),
      ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))] }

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
theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine two_integral_reduction_holds_real_of_hasDerivAt rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf (leftSummandOrSelf rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result)) ((rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.integrals[0]!).2)
    ((rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.integrals[1]!).2) (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result)) (leftFactorOfRightSummandOrOne rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g4
  have g5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g5
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g2
  have fact1 : (env "d1"+env "e1"*t)=env "d1"*(1+env "c"*t) := by rw [g0]; ring
  have fact2 : (env "d2"+env "e2"*t)=(-env "d2")*(-1+env "c"*t) := by rw [g1]; ring
  have hmneg : km < -1 := by exact_mod_cast g4
  have hw := hF.self_of_nhds
  invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq1 : kp<0 → (env "d1"+env "e1"*t) ≠ 0 := by assumption
  have domq2 : kp<0 → (env "d2"+env "e2"*t) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    all_goals coeffGuard
  · invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn1 : kp<0 → (env "d1"+env "e1"*w) ≠0 := by assumption
    have qs1 : kp+1<0 → (env "d1"+env "e1"*w) ≠0 := fun hh => qn1 (by omega)
    have qn2 : kp<0 → (env "d2"+env "e2"*w) ≠0 := by assumption
    have qs2 : kp+1<0 → (env "d2"+env "e2"*w) ≠0 := fun hh => qn2 (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    have hq1 := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_linear (env "d1") (env "e1") t) (kp+1) (by intro hj; exact domq1 (by omega))
    have hq2 := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_linear (env "d2") (env "e2") t) (kp+1) (by intro hj; exact domq2 (by omega))
    have hv := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero hdV kn (by omega)
    have hz := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (hasDerivAt_real_const_mul_id (env "f") t) (km+1) (by intro hj; exact domz (by omega))
    apply ((((hz.mul hq1).mul hq2).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq1]
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq2]
    rw [zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [real_zpow_add_one_of_neg_imp_ne_zero domz]
    rw [show km+(2:ℤ)=(km+1)+1 by omega, real_zpow_add_one_of_neg_imp_ne_zero (x:=(env "f"*t)) (m:=km+1) (by intro hh; exact domz (by omega)), real_zpow_add_one_of_neg_imp_ne_zero domz]
    rw [fact1,fact2]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (env "f"*t)^km=M
    generalize (env "d1")^kp=D1
    generalize (-env "d2")^kp=D2
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    simp only [g0,g1]
    ring_nf
    simp only [sq1,sq2]
    ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- `rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate`, stated through its shared definition. -/
def rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule := rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy

/-- counterexample: Residual I2 uses a non-integer exponent at an admissible input. -/
theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  show ¬ rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.Holds .real
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.conditions rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.body rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.result rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.integrals
  have w := rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real
  apply not_reductionHolds_of_residual_integrand_undefined _ _ w.1 w.2
  refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
  envNorm [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected : CalculusRule := { rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected"
  provenance := { rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real_integer_exponents : rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.Holds .real := rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.2.4 #19: splitting into two integrals. -/
theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.conditions
      rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.body rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.result
      rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate,
    rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, he2, ho1, hi1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbdn := chc.eventually_sqrt_factors_defined_ne_zero ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr7.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds
  have hbw9 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbdr7.and hbds7).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw90 := K.ne_zero _ _ hbw9.self_of_nhds
  have hbw10 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbdr5.and hbds5).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw100 := K.ne_zero _ _ hbw10.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (d1 + c * d1 * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (d2 + (-(c * d2)) * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm1 : P.powDefined d1 p ∧
      P.pow (d1 + c * d1 * t) p =
        P.pow d1 p * P.pow (1 + c * t) p := by
    have h := hbb.self_of_nhds
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbdr7.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbdr7.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds)) h
  have hme1 := hrm1.1
  have hrm2 : P.powDefined (-d2) p ∧
      P.pow (d2 + (-(c * d2)) * t) p =
        P.pow (-d2) p * P.pow (-1 + c * t) p := by
    have h := hbc.self_of_nhds
    rw [show d2 + (-(c * d2)) * t = -d2 * (-1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbdr5.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbdr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds)) h
  have hme2 := hrm2.1
  have hg1 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d1 + c * d1 * v)
    hd4.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d2 + (-(c * d2)) * v) hd5.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbe.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbd.self_of_nhds hbds5u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d2 + (-(c * d2)) * t) (p + 1) = P.pow (d2 + (-(c * d2)) * t) p *
    (d2 + (-(c * d2)) * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d1 + c * d1 * t) (p + 1) = P.pow (d1 + c * d1 * t) p * (d1 + c * d1 * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp5 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  simp only [hrm1.2]
  simp only [hrm2.2]
  clear hba hbb hbc hbd hbe hbdr5 hbds5 hbdr7 hbds7 hbw9 hbw10 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2
    hp3 hp4 hp5
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) (p + 1) = W3 at *
  generalize P.pow (d1 + c * d1 * t) (p + 1) = W4 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W5 at *
  generalize P.pow (d1 + c * d1 * t) p = W6 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W7 at *
  generalize P.pow (f * t) (m + 2) = W8 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W9 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W10 at *
  generalize P.pow (f * t) m = W11 at *
  generalize P.pow (-d2) p = W12 at *
  generalize P.pow d1 p = W13 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d1 + c * d1 * t = z2 at *
  generalize hz3 : d2 + (-(c * d2)) * t = z3 at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hz10 : 1 + c * t = z10 at *
  generalize hz11 : -1 + c * t = z11 at *
  generalize hz13 : -d2 = z13 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3 hz5 hz10 hz11 hz13
  grind

theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real : rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real RootDefinedPowerLaws.real
    RootOfProductLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
