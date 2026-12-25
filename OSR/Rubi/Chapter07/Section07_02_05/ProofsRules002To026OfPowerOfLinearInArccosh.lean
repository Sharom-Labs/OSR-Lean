module

public import OSR.Rubi.Chapter07.Section07_02_05.StatedRules001To034
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.InverseHyperbolicCosine
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "unpack" : tactic => `(tactic| first | tauto | grind)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 11970
  description := "RUBI 7.2.5 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n:2" "7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.5 u (a+b arccosh(c x))^n.m#2"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real_integer_exponents : rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body
    rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals
  intro env hc t hF
  have hW : env "e" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))
      (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨he, hm1⟩ := hW'
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have em1 : intValue? (env "m" + 1) = some (j + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have ep1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hj1' : j + 1 < 0 → j < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body →
      (j < 0 → env "d" + env "e" * w ≠ 0) ∧ 1 ≤ env "c" * w := by
    intro w h
    simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hk0] at h
    refine ⟨?_, ?_⟩
    · tauto
    · tauto
  have hd0 := (hD t hF.self_of_nhds).1
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (hF.mono fun w hw => (hD w hw).2)
  have hnear1 : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    ((continuous_const.mul continuous_id).continuousAt (x := t)).eventually (Ioi_mem_nhds hct)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hnear1] with w hw hw1
    have hdw := (hD w hw).1
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    have hS1 : 0 < 1 + env "c" * w := by linarith
    have hS2 : 0 < -1 + env "c" * w := by linarith
    simp [Defined, eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1, hS1.le, hS2.le, hS1.ne',
      hS2.ne', hw1.le]
    tauto
  · filter_upwards [hF] with w hw
    have hdw := (hD w hw).1
    have hdw' : j + 1 < 0 → env "d" + env "e" * w ≠ 0 := fun h => hdw (hj1' h)
    simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, he, hm1, hk0,
      (hD w hw).2]
    tauto
  · simp only [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t) ^ (j + 1) *
        (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k - 1) *
        (Real.sqrt (-1 + env "c" * t) * Real.sqrt (1 + env "c" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, ep1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result) =
        fun w => (env "d" + env "e" * w) ^ (j + 1) *
            (env "a" + env "b" * Real.arcosh (env "c" * w)) ^ k * (env "e" * (env "m" + 1))⁻¹ +
          -env "b" * env "c" * env "n" * (env "e" * (env "m" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body =
        (env "d" + env "e" * t) ^ j * (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k := by
      simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkp]
    rw [hfun, hEF]
    have hA := ((Toolkit.hasDerivAt_arcosh_const_mul hct).const_mul (env "b")).const_add (env "a")
    have hor : env "d" + env "e" * t ≠ 0 ∨ 0 ≤ j + 1 := by
      by_cases hj : j < 0
      · exact Or.inl (hd0 hj)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (j + 1) _ hor).comp t (Toolkit.hasDerivAt_real_linear (env "d") (env "e") t)
    have hQ := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    refine (((hP.mul hQ).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply]
    rw [show j + 1 - 1 = j by ring]
    have hjr : ((j + 1 : ℤ) : ℝ) = env "m" + 1 := by rw [hm]; push_cast; ring
    have hkr : ((k : ℤ) : ℝ) = env "n" := hp.symm
    rw [hjr, hkr]
    have hS1 : Real.sqrt (1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    have hS2 : Real.sqrt (-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ (k - 1) = R
    generalize (env "a" + env "b" * Real.arcosh (env "c" * t)) ^ k = R1
    generalize (env "d" + env "e" * t) ^ j = P
    generalize (env "d" + env "e" * t) ^ (j + 1) = P1
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.5 #2: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.conditions
      rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.body rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.result
      rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3⟩ := hcs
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∧ ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (-1 + c * x) 2 * I.root (1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + e * t) (m + 1) = P.pow (d + e * t) m * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize P.pow (d + e * t) (m + 1) = W3 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  grind

theorem rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real : rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.HoldsForAllExponents .real :=
  rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real
    StrictOrderLaws.real

theorem rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_complex : rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.5 #3: rewriting as the same integral. -/
theorem rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.conditions
      rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.body rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.result
      rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_real : rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .real :=
  rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_complex : rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated.HoldsForAllExponents .complex :=
  rubi07_02_05Rule003LinearPowerTimesPowerOfLinearInArccoshUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 7.2.5 #9: rewriting as another integral. -/
theorem rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, he2, hi1, ho1, hi2, ho2, ho3, hi3, ho4, -, -, -, -⟩ := hcs
  have hv1 : e1 = -(-(c * d1)) := by linear_combination he1
  subst hv1
  clear he1
  have hv2 : e2 = -(c * d2) := by linear_combination he2
  subst hv2
  clear he2
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have ho31n := oc.ne _ _ (oc.trans _ _ _ ho3 ho1)
  have ho32n := oc.ne _ _ (oc.trans _ _ _ ho3 ho2)
  have ho34n := oc.ne _ _ (oc.trans _ _ _ ho3 ho4)
  have ho4n := oc.ne _ _ ho4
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
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdr5 hbds5 hbdr7 hbds7 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W1 at *
  generalize P.pow (d1 + (-(-(c * d1))) * t) p = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W3 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (f + g * t) m = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d1 + (-(-(c * d1))) * t = z2 at *
  generalize hz3 : d2 + (-(c * d2)) * t = z3 at *
  generalize hz5 : a + b * z1 = z5 at *
  field_simp

theorem rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex :=
  rubi07_02_05Rule015ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.2.5 #19: rewriting as another integral. -/
theorem rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hi1 := hcs
  have hbcn := chc.eventually_sqrt_factors_defined_ne_zero ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W1 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex :=
  rubi07_02_05Rule026TwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `arcosh (c x)` has derivative `c / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem Section07_02_05.hasDerivAt_arcosh_const_mul_of_one_lt {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.arcosh (c * w))
      (c * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have hA := (Real.hasDerivAt_arcosh (x := c * t) h).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [show (c * t) ^ 2 - 1 = (1 + c * t) * (-1 + c * t) by ring,
    Real.sqrt_mul (by linarith)]
  ring

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction, rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction, rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction])
      have h1 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_02_05Rule002LinearPowerTimesPowerOfLinearInArccoshReductionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p,
      env "d2" = d2, env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, Hg1, -, ⟨k3, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7,
      H8⟩ := hc
  obtain rfl : p = (k2 : 𝕜) - 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ k2 H10 (by ring)
  have hz1 : d1 ^ (k2 - 1) = d1 ^ k2
      * d1⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg1).2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination d1 * h)
  have hz2 : (c * x + 1) ^ (k2 - 1) = (c * x + 1) ^ k2 * (c
      * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb1 : (d1 + (c * d1) * x) ^ (k2 - 1) = d1 ^ k2 * d1⁻¹ * ((c * x + 1) ^ k2 * (c
      * x + 1)⁻¹) := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * d1⁻¹ * ((c * x + 1) ^ k2 * (c * x + 1)⁻¹))) (k2 - 1) H10
      (by push_cast; ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ k2 H11 (by ring)
  have hz3 : (-1 : 𝕜) ^ (k2 - 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg,
      zpow_ofNat, pow_one])
  have hn2 : d2 ≠ 0 := fun h => H6 (by linear_combination -c * h)
  have hz4 : d2 ^ (k2 - 1) = d2 ^ k2
      * d2⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn2 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination -d2 * h)
  have hz5 : (c * x - 1) ^ (k2 - 1) = (c * x - 1) ^ k2 * (c
      * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k2) hn3 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hb2 : (d2 + (-(c * d2)) * x) ^ (k2 - 1) = (-1 : 𝕜) ^ k2 * (-1 : 𝕜)⁻¹ * (d2 ^ k2 * d2⁻¹)
      * ((c * x - 1) ^ k2 * (c * x - 1)⁻¹) := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
        hz4, hz5]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) - 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * (-1 : 𝕜)⁻¹ * (d2 ^ k2 * d2⁻¹) * ((c * x - 1) ^ k2 * (c * x - 1)⁻¹))) (k2 - 1) H11
      (by push_cast; ring) (by rw [hb2])
  have hn4 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp5 := L.pow_eq_of_zpow_eq (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) - 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k2
      * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp6 := L.pow_eq_of_zpow_eq (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) - 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn5 : I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := by
    rw [show I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2)) * x) 2 = I.root (d2 + (-(c
        * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10)))
  refine ⟨⟨⟨⟨H12, hp4.1⟩, ⟨hr1, hr2⟩, hn5⟩, ⟨hp1.1, hp5.1⟩, hp6.1⟩, ?_⟩
  rcases neg_one_zpow_cases (𝕜 := 𝕜) k2 with hsg | hsg
  · rw [hsg]
    have hq_1 : I.root (d2 + (-(c * d2)) * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + (c * d1) * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hn6 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn7 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn9 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hx3 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        ((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2
            * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d1 + (c * d1) * x) 2 / (d1 * d2
            * I.root (d2 + (-(c * d2)) * x) 2 * (c * x - 1) * (c * x + 1)))
            * hq_1 + (-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c
            * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1) / (d1 * I.root (d2 + (-(c
            * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 * (c * x + 1))) * hq_2
  · rw [hsg]
    have hq_1 : I.root (d2 + (-(c * d2)) * x) 2 ^ 2 = -(c * d2 * x) + d2 := by
      rw [L.root_sq _ hr2]; ring
    have hq_2 : I.root (d1 + (c * d1) * x) 2 ^ 2 = c * d1 * x + d1 := by
      rw [L.root_sq _ hr1]; ring
    have hx1 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hn6 : c * x + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
    have hn7 : (-1 : 𝕜) ≠ 0 := by
      rw [show (-1 : 𝕜) = (-1) by ring]
      exact by norm_num
    have hn9 : c * x - 1 ≠ 0 := fun h => hn3 (by linear_combination h)
    have hx2 : d1 ≠ 0 := (L.root_of_pos _ Hg1).2
    have hx3 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H11))
    have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H10))
    linear_combination (norm := (field_simp; ring))
        (-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2
            * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d1 + (c * d1) * x) 2 / (d1 * d2
            * I.root (d2 + (-(c * d2)) * x) 2 * (c * x - 1) * (c * x + 1))))
            * hq_1 + (-(-((a + I.fn .arccosh (c * x) * b) ^ k3 * (c * x + 1) ^ k2 * (c
            * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1) / (d1 * I.root (d2 + (-(c
            * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2 * (c * x + 1)))) * hq_2

theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real := rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex := rubi07_02_05Rule021ThreeLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.body rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.result rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "d2" = d2,
      env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Ho1, Hg1, Ho2, ⟨k2, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H7, H8⟩, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccosh (c * x) * b) ^ (k2 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k2
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k2
      * (a + I.fn .arccosh (c * x) * b)) (k2 + 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz1])
  have hz2 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k2 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k2) k2 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz2)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn2 : d2 ≠ 0 := fun h => H4 (by linear_combination -c * h)
  have hn3 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)) (hn2)
  have hn4 : (k2 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root (-1 * d1 * d2) 2 * ((k2 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k2 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k2 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1) hn3)))
        (hn4)
  have hn6 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.2.1) H6 (by ring)
  refine ⟨⟨hp6.1, H10, hp3.1⟩, ⟨⟨⟨⟨hp1.1, H10, hp3.1⟩, (Eq.mp (congrArg (I.rootDefined · 2)
      (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1), hn5⟩, (Eq.mp (congrArg
      (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho2).2).1), hn5⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H10 hn6 rfl, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg1 Ho2 (hc.root _ H10).2.1 (hc.root _ H10).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1) ((hc.root _ H10).2.2)))
              ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).1) hn6))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root (d2 + (-(c * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2)) / I.root (-1 * d1
      * d2) 2) hq3 ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1
      * I.root (d2 + (-(c * d2)) * x) 2 ^ 2)) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2
      * I.root (-1 + c * x) 2)) hs1 ?_
  have hs2 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccosh (c * x) * b) ^ k2 * (f + g * x) ^ k1 * d1 * (c
      * x + 1))) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2)) hs2 ?_
  have hx1 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho2).2).1) hn3)
  have hx2 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1)
          ((hc.root _ H10).2.2))
  have hx3 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H10).1) hn6)
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn9 : (k2 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize (a + X1 * b) ^ k2 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.root (1 + c * x) 2 = X7 at *
  generalize I.root (-1 * d1 * d2) 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k2 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real := rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex :=
    rubi07_02_05Rule016LinearPowerTimesTwoSqrtsOfLinearTimesPowerOfLinearInArccoshReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.body rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.result rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d1" = d1, env "e1" = e1, env "p" = p,
      env "d2" = d2, env "e2" = e2, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, Ho2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5,
      H6, H7⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H8, H9⟩, H10⟩, H11, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H9 (by push_cast; ring)
  have hn1 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination d1 * h)
  have hb1 : (d1 + (c * d1) * x) ^ k2 = d1 ^ k2 * (c * x + 1) ^ k2 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d1 + (c
      * d1) * x) 2 * (d1 ^ k2 * (c * x + 1) ^ k2)) k2 H9
      (by ring) (by rw [hb1])
  have hr2 := L.root_of_half _ _ (k2 + 1) H10 (by push_cast; ring)
  have hn2 : d2 ≠ 0 := fun h => H5 (by linear_combination -c * h)
  have hn3 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination -d2 * h)
  have hb2 : (d2 + (-(c * d2)) * x) ^ k2 = (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2 := by
    rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow]
  have hp3 := L.pow_eq_of_half_integer_exponent (v := d2 + (-(c * d2))
      * x) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d2 + (-(c * d2)) * x) 2 * ((-1 : 𝕜) ^ k2
      * d2 ^ k2 * (c * x - 1) ^ k2)) k2 H10
      (by ring) (by rw [hb2])
  have hn4 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : d1 ^ (k2 + 1) = d1 ^ k2
      * d1 := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : (c * x + 1) ^ (k2 + 1) = (c * x + 1) ^ k2 * (c
      * x + 1) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + 1 * 2⁻¹) (r := d1 ^ k2
      * d1 * ((c * x + 1) ^ k2 * (c * x + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H9))
      (by push_cast; ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow, hz1, hz2])
  have hz3 : (-1 : 𝕜) ^ (k2 + 1) = (-1 : 𝕜) ^ k2
      * (-1 : 𝕜) := zpow_eq_of_exponent_shift (n := k2) (by norm_num) 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz4 : d2 ^ (k2 + 1) = d2 ^ k2
      * d2 := zpow_eq_of_exponent_shift (n := k2) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hz5 : (c * x - 1) ^ (k2 + 1) = (c * x - 1) ^ k2 * (c
      * x - 1) := zpow_eq_of_exponent_shift (n := k2) hn3 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * (-1 : 𝕜) * (d2 ^ k2 * d2) * ((c * x - 1) ^ k2 * (c
      * x - 1))) (k2 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow, hz3,
          hz4, hz5])
  have hz6 : (a + I.fn .arccosh (c * x) * b) ^ (k3 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k3
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k3) hn4 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k3
      * (a + I.fn .arccosh (c * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz6])
  have hz7 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz7)
  have hp9 := L.pow_eq_of_zpow_eq (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := d1 ^ k2 * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp10 := L.pow_eq_of_zpow_eq (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  have hp11 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hp12 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1
      * (f + g * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (hz7)
  have hp13 := L.pow_eq_of_zpow_eq (v := d1 + (c * d1) * x) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := d1 ^ k2 * (c * x + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H9))
      (by ring) (by
      rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring, mul_zpow])
  have hp14 := L.pow_eq_of_zpow_eq (v := d2 + (-(c * d2)) * x) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := (-1 : 𝕜) ^ k2 * d2 ^ k2 * (c * x - 1) ^ k2) k2 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show d2 + (-(c * d2)) * x = (-1 : 𝕜) * d2 * (c * x - 1) by ring, mul_zpow, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2, hp11.2, hp12.2,
    hp13.2, hp14.2]
  have hn5 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg2).2)) (hn2)
  have hn6 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn7 : b * c * I.root (-1 * d1 * d2) 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k3 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H7)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho2).2).1) hn5)))
        (hn6)
  have hn8 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.2.1) H7 (by ring)
  refine ⟨⟨⟨hp12.1, H11, hp7.1⟩, hp13.1, hp14.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp5.1⟩, hp6.1⟩, H11, hp7.1⟩,
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho2).2).1), hn7⟩, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho2).2).1), hn7⟩,
          ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H11 hn8 rfl, fun h => absurd h (by decide)⟩,
          fun h => absurd h (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg2 Ho2 (hc.root _ H11).2.1 (hc.root _ H11).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H11).2.1) ((hc.root _ H11).2.2)))
              ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H11).1) hn8))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d2 + (-(c
      * d2)) * x) 2 * I.root (d1 + (c * d1) * x) 2)) / I.root (-1 * d1 * d2) 2) hq3 ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * I.root (d2 + (-(c
      * d2)) * x) 2 ^ 2)) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c
      * x) 2)) hs1 ?_
  have hs2 := L.root_sq _ hr2
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k2 * (a + I.fn .arccosh (c * x) * b) ^ k3 * (c
      * x + 1) ^ k2 * (c * x - 1) ^ k2 * d1 ^ k2 * d2 ^ k2 * (f + g * x) ^ k1 * d1 * (c
      * x + 1))) / (I.root (-1 * d1 * d2) 2 * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2)) hs2 ?_
  have hx1 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho2).2).1) hn5)
  have hx2 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H11).2.1)
          ((hc.root _ H11).2.2))
  have hx3 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H11).1) hn8)
  have hx4 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn11 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X3 at *
  generalize d1 ^ k2 = X4 at *
  generalize (c * x + 1) ^ k2 = X5 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X6 at *
  generalize (-1 : 𝕜) ^ k2 = X7 at *
  generalize d2 ^ k2 = X8 at *
  generalize (c * x - 1) ^ k2 = X9 at *
  generalize (a + X1 * b) ^ k3 = X10 at *
  generalize I.root (-1 + c * x) 2 = X11 at *
  generalize I.root (1 + c * x) 2 = X12 at *
  generalize I.root (-1 * d1 * d2) 2 = X13 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real := rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex :=
    rubi07_02_05Rule018ThreeLinearPowersTimesPowerOfLinearInArccoshReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.conditions rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.body rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.result rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "n" = n, env "d1" = d1, env "e1" = e1, env "d2" = d2, env "e2" = e2 at *
  obtain ⟨hq1, hq2, ⟨k1, rfl⟩, Hg1, Hg2, Ho1, Ho2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨H7, H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := a + b * I.fn .arccosh (c * x)) (e := n + 1) (r := P.pow (a + b
      * I.fn .arccosh (c * x)) n * (a + b * I.fn .arccosh (c * x))) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hz1 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := a + b * I.fn .arccosh (c * x)) (e := n + 1 + -1) (r := P.pow (a + b
      * I.fn .arccosh (c * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hn1 : d2 ≠ 0 := fun h => H6 (by linear_combination -c * h)
  have hn2 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg2).2)) (hn1)
  have hn3 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn4 : b * c * I.root (-1 * d1 * d2) 2 * (n + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * (n + 1) = b * c * I.root (-1 * d1 * d2) 2
        * (n + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1) hn2)))
        (hn3)
  have hn5 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2.1) H4 (by ring)
  refine ⟨⟨hp5.1, H8, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H8, hp2.1⟩, (Eq.mp (congrArg (I.rootDefined · 2)
      (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1), hn4⟩, (Eq.mp (congrArg
      (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg2 Ho1).2).1), hn4⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arccosh hc H8 hn5 rfl, fun h => absurd h (by decide)⟩, fun h => absurd h
      (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg2 Ho1 (hc.root _ H8).2.1 (hc.root _ H8).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H8).2.1) ((hc.root _ H8).2.2))) ((L.root_ne_zero
              (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H8).1) hn5))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.fn .arccosh (c * x)) n * (f + g
      * x) ^ k1)) / (I.root (d2 + (-(c * d2)) * x) 2 * I.root (-1 * d1 * d2) 2 * I.root (d1 + (c
      * d1) * x) 2)) hq3 ?_
  have hn8 : c * x - 1 ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn9 : d2 + (-(c * d2)) * x ≠ 0 := by
    rw [show d2 + (-(c * d2)) * x = (-1) * d2 * (c * x - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn8)
  have hx1 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero H11 hn9)
  have hx2 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg2 Ho1).2).1) hn2)
  have hn10 : c * x + 1 ≠ 0 := fun h => (hc.root _ H8).2.2 (by linear_combination h)
  have hn11 : d1 + (c * d1) * x ≠ 0 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring]
    exact mul_ne_zero ((L.root_of_pos _ Hg2).2) (hn10)
  have hx3 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero H10 hn11)
  have hx4 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H8).2.1)
          ((hc.root _ H8).2.2))
  have hx5 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H8).1) hn5)
  have hx6 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn12 : n + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize (f + g * x) ^ k1 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.root (1 + c * x) 2 = X7 at *
  generalize I.root (-1 * d1 * d2) 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_real : rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .real := rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_complex : rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.HoldsForAllExponents .complex :=
    rubi07_02_05Rule019LinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.conditions rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.body rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.result rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF hN ⊢
  generalize env "h" = h₀, env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b,
      env "c" = c, env "n" = n, env "d1" = d1, env "e1" = e1, env "d2" = d2, env "e2" = e2 at *
  obtain ⟨hq1, hq2, Hg1, Ho1, ⟨k1, rfl⟩, Hg2, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : e1 = c * d1 := by linear_combination hq1
  obtain rfl : e2 = -(c * d2) := by linear_combination hq2
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hn1 : a + I.fn .arccosh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arccosh (c * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  have hz1 : (a + I.fn .arccosh (c * x) * b) ^ (k1 + 1) = (a + I.fn .arccosh (c * x) * b) ^ k1
      * (a + I.fn .arccosh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k1) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜) + 1) (r := (a + I.fn .arccosh (c * x) * b) ^ k1
      * (a + I.fn .arccosh (c * x) * b)) (k1 + 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, hz1])
  have hp3 := L.shift (v := f + g * x) (e := m + -1) (r := P.pow (f + g * x) m * (f + g
      * x)⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arccosh (c
      * x)) (e := (k1 : 𝕜) + 1 + -1) (r := (a + I.fn .arccosh (c * x)
      * b) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (by
      rw [show a + b * I.fn .arccosh (c * x) = (a + I.fn .arccosh (c * x) * b) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn2 : d2 ≠ 0 := fun h => H7 (by linear_combination -c * h)
  have hn3 : -1 * d1 * d2 ≠ 0 := by
    rw [show -1 * d1 * d2 = (-1) * d1 * d2 by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)) (hn2)
  have hn4 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg2 Hg2
      (by push_cast; linear_combination h)
  have hn5 : b * c * I.root (-1 * d1 * d2) 2 * ((k1 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root (-1 * d1 * d2) 2 * ((k1 : 𝕜) + 1) = b * c * I.root (-1 * d1 * d2) 2
        * ((k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (H5)) ((L.root_ne_zero (Eq.mp (congrArg
        (I.rootDefined · 2) (by ring)) (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho1).2).1) hn3)))
        (hn4)
  have hn6 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2.1) H5 (by ring)
  refine ⟨⟨⟨H10, hp2.1⟩, (L.pow.ne_zero _ _ H8)⟩, ⟨⟨⟨⟨⟨H8, H9⟩, H10, hp2.1⟩,
      (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho1).2).1), hn5⟩, (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (L.root_of_pos _ (S.neg_mul_pos _ _ Hg1 Ho1).2).1), hn5⟩,
          ⟨⟨fun _ => FunctionHasDerivativeAt.ln lc H9 rfl, fun _ => FunctionHasDerivativeAt.arccosh hc H10 hn6 rfl⟩,
          fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq3 : I.root (-1 * d1 * d2) 2 = I.root (d1 + (c * d1) * x) 2 * I.root (d2 + (-(c * d2))
      * x) 2 * (I.root (-1 + c * x) 2)⁻¹ * (I.root (1 + c * x) 2)⁻¹ :=
      root_eq_mul_roots_of_linear_radicands S L (d₁ := d1) (d₂ := d2) (u := c
          * x) Hg1 Ho1 (hc.root _ H10).2.1 (hc.root _ H10).1 ((L.root_ne_zero (Eq.mp (congrArg
              (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1) ((hc.root _ H10).2.2)))
              ((L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).1) hn6))
      (by ring) (by ring) (by ring) (by ring) (by ring)
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arccosh (c * x) * b) ^ k1 * I.ln (h₀ * P.pow (f + g
      * x) m))) / (I.root (d2 + (-(c * d2)) * x) 2 * I.root (-1 * d1 * d2) 2 * I.root (d1 + (c
      * d1) * x) 2)) hq3 ?_
  have hx1 : P.pow (f + g * x) m ≠ 0 := (L.pow_ne H8)
  have hn9 : c * x - 1 ≠ 0 := fun h => hn6 (by linear_combination h)
  have hn10 : d2 + (-(c * d2)) * x ≠ 0 := by
    rw [show d2 + (-(c * d2)) * x = (-1) * d2 * (c * x - 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn2)) (hn9)
  have hx2 : I.root (d2 + (-(c * d2)) * x) 2 ≠ 0 := (L.root_ne_zero H13 hn10)
  have hx3 : I.root (-1 * d1
      * d2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (L.root_of_pos _
          (S.neg_mul_pos _ _ Hg1 Ho1).2).1) hn3)
  have hn11 : c * x + 1 ≠ 0 := fun h => (hc.root _ H10).2.2 (by linear_combination h)
  have hn12 : d1 + (c * d1) * x ≠ 0 := by
    rw [show d1 + (c * d1) * x = d1 * (c * x + 1) by ring]
    exact mul_ne_zero ((L.root_of_pos _ Hg1).2) (hn11)
  have hx4 : I.root (d1 + (c * d1) * x) 2 ≠ 0 := (L.root_ne_zero H12 hn12)
  have hx5 : I.root (1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H10).2.1)
          ((hc.root _ H10).2.2))
  have hx6 : I.root (-1 + c
      * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (hc.root _ H10).1) hn6)
  have hx7 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn13 : (k1 : 𝕜) + 1 ≠ 0 := fun h => hn4 (by linear_combination h)
  generalize I.fn .arccosh (c * x) = X1 at *
  generalize P.pow (f + g * x) m = X2 at *
  generalize (a + X1 * b) ^ k1 = X3 at *
  generalize I.root (d1 + (c * d1) * x) 2 = X4 at *
  generalize I.root (d2 + (-(c * d2)) * x) 2 = X5 at *
  generalize I.ln (h₀ * X2) = X6 at *
  generalize I.root (-1 + c * x) 2 = X7 at *
  generalize I.root (1 + c * x) 2 = X8 at *
  generalize I.root (-1 * d1 * d2) 2 = X9 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k1 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads], fun E _ =>
    rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi07_02_05Rule023LogOfLinearPowerTimesPowerOfLinearInArccoshOverTwoSqrtsOfLinearReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)
        (ArccoshDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi
