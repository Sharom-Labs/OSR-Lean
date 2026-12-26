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
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate` used for other variants. -/
def rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy with
    result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "p"))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))] }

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
theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reduction_holds_real_of_hasDerivAt rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result) ((rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.integrals[0]!).2)
    (leftFactorOfRightSummandOrOne rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g3
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw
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
  have hnpos : 0 < kn := by exact_mod_cast g1
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = (-env "d")*(1+env "c"*t)*(-1+env "c"*t) := by rw [he]; ring
  have hw := hF.self_of_nhds
  invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by intro hz; rw [hz] at he; simp at he; tauto
  have hd : env "d" ≠ 0 := by intro hz; simp [hz] at he; tauto
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en]
    have hq := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t) (kp+1) (by intro hj; exact domq (by omega))
    have hv := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero hdV kn (by omega)
    apply ((hq.mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq]
    rw [zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [fact]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (-env "d")^kp=D
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    rw [he]
    ring_nf
    simp only [sq1,sq2]
    ring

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
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- `rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate`, stated through its shared definition. -/
def rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule := rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy

/-- counterexample: Residual I1 uses a non-integer exponent at an admissible input. -/
theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  show ¬ rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.Holds .real
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.conditions rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.body rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.result rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.integrals
  have w := rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real
  apply not_reductionHolds_of_residual_integrand_undefined _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected : CalculusRule := { rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected"
  provenance := { rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real_integer_exponents : rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.Holds .real := rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.2.4 #3: lowering `n` by 1. -/
theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.conditions
      rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.body rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.result
      rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate,
    rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hbw7 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbbr3.and hbbs3).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw70 := K.ne_zero _ _ hbw7.self_of_nhds
  have hbw8 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbbr5.and hbbs5).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw80 := K.ne_zero _ _ hbw8.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined (-d) p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow (-d) p * (P.pow (-1 + c * t) p * P.pow (1 + c * t) p) := by
    have h := hba.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = -d * ((-1 + c * t) * (1 + c * t)) by ring] at h ⊢
    exact rm.defined_and_pow_mul_mul _ _ _ _ hbbr3.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds))
      hbbr5.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)) h
  have hme := hrm.1
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  simp only [hrm.2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hbw7 hbw8 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W5 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W6 at *
  generalize P.pow (-d) p = W7 at *
  generalize hz1 : d + (-(c ^ 2 * d)) * t ^ 2 = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz8 : -1 + c * t = z8 at *
  generalize hz9 : 1 + c * t = z9 at *
  generalize hz10 : -d = z10 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz8 hz9 hz10
  have hsq : d + (-(c ^ 2 * d)) * t ^ 2 = -(d * (z2 ^ 2 * z3 ^ 2)) := by
    rw [hbbr32, hbbr52]
    ring
  have hd0 : d ≠ 0 := by grind
  rw [hsq]
  field_simp
  ring

theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real : rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real RootDefinedPowerLaws.real
    RootOfProductLaws.real StrictOrderLaws.real

end

end OSR.Rubi
