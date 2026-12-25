module

public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
public import OSR.SymDeriv
public import OSR.Toolkit.ReciprocalSubstitution
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_06.Lemmas
import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRules026To039OfXPower
import OSR.Toolkit.BinomialProducts
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.Section01_01_03_06.real_intValue_add _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub_add_one

theorem Section01_01_03_06.zpow_sub_one_mul_self {x : ℝ} {n : ℤ} (hn : 0 < n ∨ x ≠ 0) :
    x^(n + -1) * x = x^n := by
  have h : n + -1 < 0 → x ≠ 0 := by rcases hn with h | h <;> grind
  simpa using (real_zpow_add_one_of_neg_imp_ne_zero (m := n + -1) h).symm

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "g") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "q"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "q", "m", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12182
  description := "RUBI 1.1.3.6 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:10" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#10"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.Section01_01_03_06.real_intValue_add _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub_add_one
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals
  refine reduction_holds_real_of_hasDerivAt _ (leftSummandOrSelf rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result) (rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOne rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    Section01_01_03_06.exponents_are_int_of_defined env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hpcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hncast, hmcast] at hc3
  have hc4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  simp [Condition.Holds, Defined, eval, hncast, hpcast] at hc4
  have ht := hF.self_of_nhds
  simp [rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmn : 0 ≤ km-kn := by
    have h : (0:ℝ) < ((km-kn+1:ℤ):ℝ) := by push_cast; linarith
    have hi : (0:ℤ) < km-kn+1 := by exact_mod_cast h
    omega
  clear hcs
  have hS : km-kn < 0 → env "g" * t ≠ 0 := by
    intro h
    omega
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := hasDerivAt_monomial_mul_two_binomial_zpow (r := km-kn) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "g")^(kn + -1) * ((env "b")*(env "e") + -((env "a")*(env "f"))) * ((env "b")*(kn:ℝ)*((env "b")*(env "c") + -((env "a")*(env "d")))*((kp:ℝ)+1))⁻¹
    have hfun : (fun z => eval FieldInterpretation.real (Function.update env "x" z) (leftSummandOrSelf rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result)) =
        fun z => C * ((env "g" * z)^((km-kn)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff, C]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x := (env "a" + env "b" * t ^ kn)) hU]
    have splitM : (env "g" * t) ^ km = (env "g" * t) ^ (km-kn) * ((env "g")^kn * t^kn) := by
      conv_lhs => rw [show km = (km-kn)+kn by omega]
      rw [zpow_add' (Or.inr (Or.inl (by omega))), mul_zpow (env "g") t kn]
    rw [splitM, ← Section01_01_03_06.zpow_sub_one_mul_self (x := env "g") (n := kn) (Or.inl hnpos)]
    generalize (env "g"*t)^(km-kn) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^(kn + -1) = G
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:14"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "g") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "g") (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1))) (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "q"))) (.int 1))) (.app2 .mul (.var "b") (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1)))))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p", "q", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1)))) (.int 1))) (.int 0)]
  priority := 12106
  description := "RUBI 1.1.3.6 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:14" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.Section01_01_03_06.real_intValue_add _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub_add_one
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals
  refine reduction_holds_real_of_hasDerivAt _ (leftSummandOrSelf rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result) (rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOne rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    Section01_01_03_06.exponents_are_int_of_defined env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hncast, hmcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Condition.Holds, Defined, eval, hncast, hmcast, hpcast, hqcast] at hc3
  have ht := hF.self_of_nhds
  simp [rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmn : 0 ≤ km-kn := by
    have h : (0:ℝ) < ((km-kn+1:ℤ):ℝ) := by push_cast; linarith
    have hi : (0:ℤ) < km-kn+1 := by exact_mod_cast h
    omega
  clear hcs
  have hS : km-kn < 0 → env "g" * t ≠ 0 := by
    intro h
    omega
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := hasDerivAt_monomial_mul_two_binomial_zpow (r := km-kn) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "f")*(env "g")^(kn + -1) * ((env "b")*(env "d")*((km:ℝ)+(kn:ℝ)*((kp:ℝ)+(kq:ℝ)+1)+1))⁻¹
    have hfun : (fun z => eval FieldInterpretation.real (Function.update env "x" z) (leftSummandOrSelf rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result)) =
        fun z => C * ((env "g" * z)^((km-kn)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff, C]
    have splitM : (env "g" * t) ^ km = (env "g" * t) ^ (km-kn) * ((env "g")^kn * t^kn) := by
      conv_lhs => rw [show km = (km-kn)+kn by omega]
      rw [zpow_add' (Or.inr (Or.inl (by omega))), mul_zpow (env "g") t kn]
    rw [splitM, ← Section01_01_03_06.zpow_sub_one_mul_self (x := env "g") (n := kn) (Or.inl hnpos)]
    generalize (env "g"*t)^(km-kn) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^(kn + -1) = G
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.pow (.var "g") (.var "n"))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.var "c")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "n")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "q"))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "p", "q", "m", "n"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 12125
  description := "RUBI 1.1.3.6 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:15" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#15"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.Section01_01_03_06.real_intValue_add _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub_add_one
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

set_option maxHeartbeats 1500000 in
theorem rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.body rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.integrals
  refine reduction_holds_real_of_hasDerivAt _ (leftSummandOrSelf rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.result) (rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.integrals.head!.2)
    (leftFactorOfRightSummandOrOne rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  obtain ⟨km, kn, kp, kq, hmcast, hncast, hpcast, hqcast⟩ :=
    Section01_01_03_06.exponents_are_int_of_defined env t hF.self_of_nhds
  have hc1 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hncast] at hc1
  have hc2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, hmcast] at hc2
  have hc3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  simp [Condition.Holds, Defined, eval, hmcast] at hc3
  have ht := hF.self_of_nhds
  simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff] at ht
  repeat' casesm* _ ∧ _
  have hnpos : 0 < kn := by exact_mod_cast hc1
  have hmneg : km < -1 := by exact_mod_cast hc2
  have hgn : env "g" ≠ 0 := by assumption
  have htn : t ≠ 0 := by grind
  have hgpow := zpow_ne_zero kn hgn
  clear hcs
  have hS : km < 0 → env "g" * t ≠ 0 := by
    intro h
    apply mul_ne_zero <;> tauto
  have hU : kp < 0 → (env "a" + env "b" * t ^ kn) ≠ 0 := by assumption
  have hV : kq < 0 → (env "c" + env "d" * t ^ kn) ≠ 0 := by assumption
  have hN : t ≠ 0 ∨ 0 ≤ kn := by
    by_cases h : kn < 0
    · left; tauto
    · right; omega
  have hP := hasDerivAt_monomial_mul_two_binomial_zpow (r := km) hN hS hU hV
  refine ⟨?_, ?_, ?_⟩
  · binSimp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff]
    all_goals (repeat' apply And.intro) <;> binConstant
  · filter_upwards [hF] with v hv
    binSimp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff] at hv ⊢
    repeat' casesm* _ ∧ _
    have hGU : kp < 0 → env "a" + env "b" * v^kn ≠ 0 := by assumption
    have hGV : kq < 0 → env "c" + env "d" * v^kn ≠ 0 := by assumption
    have hGM : km < 0 → env "g" ≠ 0 ∧ v ≠ 0 := by assumption
    have hGU1 : kp+1 < 0 → env "a" + env "b" * v^kn ≠ 0 := fun hx => hGU (by omega)
    have hGV1 : kq+1 < 0 → env "c" + env "d" * v^kn ≠ 0 := fun hx => hGV (by omega)
    have hGM1 : km+1 < 0 → env "g" ≠ 0 ∧ v ≠ 0 := fun hx => hGM (by omega)
    repeat' apply And.intro
    all_goals binDomain hGM
  · let C : ℝ := (env "e") * ((env "a")*(env "c")*(env "g")*((km:ℝ)+1))⁻¹
    have hfun : (fun z => eval FieldInterpretation.real (Function.update env "x" z) (leftSummandOrSelf rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.result)) =
        fun z => C * ((env "g" * z)^((km)+1) * (env "a"+env "b"*z^kn)^(kp+1) * (env "c"+env "d"*z^kn)^(kq+1)) := by
      funext z
      binSimp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff, C]
      ring
    rw [hfun]
    apply (hP.const_mul C).congr_deriv
    binSimp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hncast, hmcast, hpcast, hqcast, intValue?_eq_some_iff, C]
    rw [zpow_add₀ (mul_ne_zero hgn htn) km kn, mul_zpow (env "g") t kn]
    generalize (env "g"*t)^(km) = M
    generalize (env "a" + env "b" * t ^ kn)^kp = P
    generalize (env "c" + env "d" * t ^ kn)^kq = Q
    generalize t^kn = y
    generalize (env "g")^kn = G at hgpow ⊢
    field_simp (disch := first | assumption | positivity | exact_mod_cast (by assumption : kn ≠ 0))
    ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "n") (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 2)))) (.int 1))) (.pow (.var "x") (.var "n"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "q", "n", "p"]
  conditions := [.int (.var "n"),
    .gt (.var "n") (.int 0),
    .gt (.int (-1)) (.var "p"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "g")) (.var "n")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 12161
  description := "RUBI 1.1.3.6 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:11" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#11"

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_eq_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast
attribute [local simp] _root_.OSR.Rubi.Section01_01_03_06.real_intValue_add _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub _root_.OSR.Rubi.Section01_01_03_06.real_intValue_sub_add_one
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "binConstant" : tactic =>
  `(tactic| first | assumption | omega | tauto | grind (ematch := 0))
local macro "binDomain" h:ident : tactic =>
  `(tactic| first | assumption | omega | (intro hx; exfalso; omega) |
    (intro hx; exact $h (by omega)) | (intro hx; exact ($h (by omega)).1) |
    (intro hx; exact ($h (by omega)).2) | grind (ematch := 0) -ring)

theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.Holds .real := by
  intro env hc t hF
  apply rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents env _ t hF
  intro c h
  simp only [rubi01_01_03_06Rule029XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl
  · exact hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · exact hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "r"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19076
  description := "RUBI 1.1.3.6 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:5" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#5"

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
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [CharZero 𝕜]

set_option maxHeartbeats 1000000 in
/-- RUBI rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate: `u = g(x)`. -/
theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) (C : DerivativeLaws I) :
    SubstitutionHolds I "x" rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.conditions rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.body rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.result rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.integrals
      rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hm2 : I.toInt? (-2 : 𝕜) = some (-2) := by simpa using FieldInterpretation.toInt?_cast I (-2)
  have h2 : I.toInt? (2 : 𝕜) = some 2 := by simpa using FieldInterpretation.toInt?_cast I 2
  have hm11 : I.toInt? (-1 + -1 : 𝕜) = some (-2) := by
    rw [show (-1 + -1 : 𝕜) = -2 by norm_num]; exact hm2
  refine substitutionHolds_of_chain_rule_pointwise C _ (rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.integrals.head!.2) (rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.substs.head!.2) (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1))))
    (by decide) (by decide) ?_
  intro env hcs t hF
  have hc0 := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc0
  have hc1 := hcs (.ne (.var "n") (.int 0)) (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hc1
  rcases hkm : I.toInt? (env "m") with _ | km
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkm] at h0
  have hem : env "m" = (km : 𝕜) := (I.toInt?_eq _ _).1 hkm
  have hom1 : I.toInt? ((-1 : 𝕜) + (km : 𝕜)) = some (-1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm1 : I.toInt? ((km : 𝕜) + (-1 : 𝕜)) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom2 : I.toInt? ((1 : 𝕜) + (km : 𝕜)) = some (1 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm2 : I.toInt? ((km : 𝕜) + (1 : 𝕜)) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom3 : I.toInt? ((-2 : 𝕜) + (km : 𝕜)) = some (-2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm3 : I.toInt? ((km : 𝕜) + (-2 : 𝕜)) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hom4 : I.toInt? ((2 : 𝕜) + (km : 𝕜)) = some (2 + km) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqm4 : I.toInt? ((km : 𝕜) + (2 : 𝕜)) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm1 : I.toInt? ((km : 𝕜) - 1) = some (km - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsm2 : I.toInt? ((km : 𝕜) - 2) = some (km - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkmp1 : I.toInt? (env "m" + 1) = some (km + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmp2 : I.toInt? (env "m" + 2) = some (km + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm1 : I.toInt? (env "m" + -1) = some (km + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  have hkmm2 : I.toInt? (env "m" + -2) = some (km + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkm]; push_cast; ring)
  rcases hkn : I.toInt? (env "n") with _ | kn
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkn] at h0
  have hen : env "n" = (kn : 𝕜) := (I.toInt?_eq _ _).1 hkn
  have hon1 : I.toInt? ((-1 : 𝕜) + (kn : 𝕜)) = some (-1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn1 : I.toInt? ((kn : 𝕜) + (-1 : 𝕜)) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon2 : I.toInt? ((1 : 𝕜) + (kn : 𝕜)) = some (1 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn2 : I.toInt? ((kn : 𝕜) + (1 : 𝕜)) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon3 : I.toInt? ((-2 : 𝕜) + (kn : 𝕜)) = some (-2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn3 : I.toInt? ((kn : 𝕜) + (-2 : 𝕜)) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hon4 : I.toInt? ((2 : 𝕜) + (kn : 𝕜)) = some (2 + kn) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqn4 : I.toInt? ((kn : 𝕜) + (2 : 𝕜)) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn1 : I.toInt? ((kn : 𝕜) - 1) = some (kn - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsn2 : I.toInt? ((kn : 𝕜) - 2) = some (kn - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hknp1 : I.toInt? (env "n" + 1) = some (kn + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknp2 : I.toInt? (env "n" + 2) = some (kn + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm1 : I.toInt? (env "n" + -1) = some (kn + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  have hknm2 : I.toInt? (env "n" + -2) = some (kn + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkn]; push_cast; ring)
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkp] at h0
  have hep : env "p" = (kp : 𝕜) := (I.toInt?_eq _ _).1 hkp
  have hop1 : I.toInt? ((-1 : 𝕜) + (kp : 𝕜)) = some (-1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp1 : I.toInt? ((kp : 𝕜) + (-1 : 𝕜)) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop2 : I.toInt? ((1 : 𝕜) + (kp : 𝕜)) = some (1 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp2 : I.toInt? ((kp : 𝕜) + (1 : 𝕜)) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop3 : I.toInt? ((-2 : 𝕜) + (kp : 𝕜)) = some (-2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp3 : I.toInt? ((kp : 𝕜) + (-2 : 𝕜)) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hop4 : I.toInt? ((2 : 𝕜) + (kp : 𝕜)) = some (2 + kp) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqp4 : I.toInt? ((kp : 𝕜) + (2 : 𝕜)) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp1 : I.toInt? ((kp : 𝕜) - 1) = some (kp - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsp2 : I.toInt? ((kp : 𝕜) - 2) = some (kp - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkpp1 : I.toInt? (env "p" + 1) = some (kp + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpp2 : I.toInt? (env "p" + 2) = some (kp + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm1 : I.toInt? (env "p" + -1) = some (kp + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  have hkpm2 : I.toInt? (env "p" + -2) = some (kp + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkp]; push_cast; ring)
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkq] at h0
  have heq : env "q" = (kq : 𝕜) := (I.toInt?_eq _ _).1 hkq
  have hoq1 : I.toInt? ((-1 : 𝕜) + (kq : 𝕜)) = some (-1 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq1 : I.toInt? ((kq : 𝕜) + (-1 : 𝕜)) = some (kq + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq2 : I.toInt? ((1 : 𝕜) + (kq : 𝕜)) = some (1 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq2 : I.toInt? ((kq : 𝕜) + (1 : 𝕜)) = some (kq + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq3 : I.toInt? ((-2 : 𝕜) + (kq : 𝕜)) = some (-2 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq3 : I.toInt? ((kq : 𝕜) + (-2 : 𝕜)) = some (kq + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hoq4 : I.toInt? ((2 : 𝕜) + (kq : 𝕜)) = some (2 + kq) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqq4 : I.toInt? ((kq : 𝕜) + (2 : 𝕜)) = some (kq + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsq1 : I.toInt? ((kq : 𝕜) - 1) = some (kq - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsq2 : I.toInt? ((kq : 𝕜) - 2) = some (kq - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkqp1 : I.toInt? (env "q" + 1) = some (kq + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqp2 : I.toInt? (env "q" + 2) = some (kq + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqm1 : I.toInt? (env "q" + -1) = some (kq + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  have hkqm2 : I.toInt? (env "q" + -2) = some (kq + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkq]; push_cast; ring)
  rcases hkr : I.toInt? (env "r") with _ | kr
  · exfalso
    have h0 := hF.self_of_nhds
    simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hkr] at h0
  have her : env "r" = (kr : 𝕜) := (I.toInt?_eq _ _).1 hkr
  have hor1 : I.toInt? ((-1 : 𝕜) + (kr : 𝕜)) = some (-1 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr1 : I.toInt? ((kr : 𝕜) + (-1 : 𝕜)) = some (kr + -1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor2 : I.toInt? ((1 : 𝕜) + (kr : 𝕜)) = some (1 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr2 : I.toInt? ((kr : 𝕜) + (1 : 𝕜)) = some (kr + 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor3 : I.toInt? ((-2 : 𝕜) + (kr : 𝕜)) = some (-2 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr3 : I.toInt? ((kr : 𝕜) + (-2 : 𝕜)) = some (kr + -2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hor4 : I.toInt? ((2 : 𝕜) + (kr : 𝕜)) = some (2 + kr) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hqr4 : I.toInt? ((kr : 𝕜) + (2 : 𝕜)) = some (kr + 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsr1 : I.toInt? ((kr : 𝕜) - 1) = some (kr - 1) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hsr2 : I.toInt? ((kr : 𝕜) - 2) = some (kr - 2) :=
    (I.toInt?_eq _ _).2 (by push_cast; ring)
  have hkrp1 : I.toInt? (env "r" + 1) = some (kr + 1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrp2 : I.toInt? (env "r" + 2) = some (kr + 2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrm1 : I.toInt? (env "r" + -1) = some (kr + -1) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hkrm2 : I.toInt? (env "r" + -2) = some (kr + -2) :=
    (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hkr]; push_cast; ring)
  have hzm : (km : 𝕜) = (kn : 𝕜) - 1 := by
    have h := hcs (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 1)) (.int 0)) (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate])
    simp [Condition.Holds, Defined, eval, (I.toInt?_eq _ _).1 hkm, (I.toInt?_eq _ _).1 hkn] at h
    linear_combination h
  have hzim : km = kn - 1 := by exact_mod_cast hzm
  subst hzim
  try simp only [hem, hen, Int.cast_eq_zero] at hc0 hc1
  have h0 := hF.self_of_nhds
  simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hem, hen, hep, heq, her, FieldInterpretation.toInt?_cast] at h0
  casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Defined, eval, hm1, hc1, hen]
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hen, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> rcases lt_or_ge kr 0 with hsr | hsr <;> simp_all
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hen, FieldInterpretation.toInt?_cast]
    assumption
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, eval, IsDifferentiable, Expr.varList, hen, hep, heq, her, FieldInterpretation.toInt?_cast]
    rcases lt_or_ge kn 0 with hsn | hsn <;> rcases lt_or_ge kp 0 with hsp | hsp <;> rcases lt_or_ge kq 0 with hsq | hsq <;> rcases lt_or_ge kr 0 with hsr | hsr <;> simp_all
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, Defined, eval, hen, hep, heq, her, FieldInterpretation.toInt?_cast]
    simp_all
  · simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, eval, derivativeExpr, hm1, hem, hen, hsn1, hqn1, hep, heq, her, FieldInterpretation.toInt?_cast]
    try field_simp
    try ring

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.Holds .real := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real DerivativeLaws.real

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.Holds .complex := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.3.6 #4: rewriting as the same integral. -/
theorem rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.conditions
      rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.body rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.result
      rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_real : rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_complex : rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule004XPowerTimesThreeBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.3.6 #16: rewriting as the same integral. -/
theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.conditions
      rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.body rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.result
      rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "g" = g, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_real : rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_complex : rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule018XPowerTimesBinomialPowerTimesBinomialOverBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #11: raising the exponent of `a + b x^n` for a positive integer `n`. -/
theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.body
      rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨-, -, -, ⟨⟨⟨ha, -⟩, hn⟩, hr⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (-((b * e + -(a * f)) * (a * g * n * (b * c + -(a * d)) * (p + 1))⁻¹))).add
    (h1.const_mul ((a * n * (b * c + -(a * d)) * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule013XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #10: raising the exponent of `a + b x^n` and lowering that of `g x` for a positive integer `n`.
  -/
theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions
      rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body
      rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, -, ⟨⟨hb, hn⟩, hr⟩, hp⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := Toolkit.scaled_pow_sub_int_eq_mul_inv (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.2.1
  have hMi := hM.mono fun x hx => K.defined_add_one hx
  obtain ⟨hgn, hgn0, hy0, -, hlow⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  have hgi := K.defined_add_neg_one hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hMi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (P.pow g (n + -1) * (b * e + -(a * f)) * (b * n * (b * c + -(a * d)) * (p + 1))⁻¹)).add
    (h1.const_mul (-(P.pow g n * (b * n * (b * c + -(a * d)) * (p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one (m + -n) hX0, hlow, K.pow_add_neg_one n hg, K.pow_add_one p hA0, K.pow_add_one
    q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  generalize hs : b * c + -(a * d) = s at hr ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs]
  ring

theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real : rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex : rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule012XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #14: lowering the exponent of `g x` for a positive integer `n`. -/
theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.conditions
      rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.body
      rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.result rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨hb, hd⟩, hs0⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := Toolkit.scaled_pow_sub_int_eq_mul_inv (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.2.1
  have hMi := hM.mono fun x hx => K.defined_add_one hx
  obtain ⟨hgn, hgn0, hy0, -, hlow⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  have hgi := K.defined_add_neg_one hgn
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hMi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (f * P.pow g (n + -1) * (b * d * (m + n * (p + q + 1) + 1))⁻¹)).add
    (h1.const_mul (-(P.pow g n * (b * d * (m + n * (p + q + 1) + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one (m + -n) hX0, hlow, K.pow_add_neg_one n hg, K.pow_add_one p hA0, K.pow_add_one
    q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize hs' : m + n * (p + q + 1) + 1 = s at hs0 ⊢
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC, ← hs']
  ring

theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_real : rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_complex : rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule016XPowerTimesTwoBinomialPowersTimesBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #15: raising the exponent of `g x` for a positive integer `n`. -/
theorem rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.conditions
      rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.body
      rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨k, hk⟩, -, -, ⟨⟨ha, hc⟩, -⟩, hm⟩ := hcs
  obtain ⟨⟨⟨hX, hN, hA⟩, -, hC⟩, -⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hg := left_ne_zero_of_mul hX0
  have ht := right_ne_zero_of_mul hX0
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hC0 := K.ne_zero _ _ hC.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXi
  have hAi := hA.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hAi
  have hCi := hC.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hCi
  have hs (x : 𝕜) := Toolkit.scaled_pow_add_eq_mul (x := x) (m := m) K hg ((I.toInt?_eq _ _).1 hk)
  have hM := (hN.and hX).mono fun x hx => (hs x hx.1 hx.2).2.2.1
  obtain ⟨hgn, hgn0, -, hup⟩ := hs t hN.self_of_nhds hX.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have h := ((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hAi.self_of_nhds)).mul
    (K.hasDerivAt_binomial_pow_div hN.self_of_nhds hCi.self_of_nhds)).const_mul
    (e * (a * c * g * (m + 1))⁻¹)).add (h1.const_mul ((a * c * P.pow g n * (m + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [hup, K.pow_add_one m hX0, K.pow_add_one p hA0, K.pow_add_one q hC0]
  generalize P.pow (g * t) m = X
  generalize P.pow g n = gn at *
  generalize P.pow (a + b * P.pow t n) p = U
  generalize P.pow (c + d * P.pow t n) q = V
  generalize P.pow t n = y at *
  generalize hzA : a + b * y = Az at hA0 ⊢
  generalize hzC : c + d * y = Cz at hC0 ⊢
  field_simp
  rw [← hzA, ← hzC]
  ring

theorem rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- #5: the substitution `u = x^n` for `m = n - 1`. -/
theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.conditions
      rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.body
      rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.result rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.integrals
        rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hm, hn0⟩ := hcs
  obtain rfl : m = n + -1 := by linear_combination hm
  obtain ⟨⟨⟨-, hN, hA⟩, -, hC⟩, -, hE⟩ := hF
  have ht := K.ne_zero _ _ hN.self_of_nhds
  refine ⟨⟨hN, ⟨K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    K.defined_affine_nhds hE.self_of_nhds⟩,
    fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  convert (hΦ.comp t (K.hasDerivAt_pow_div hN.self_of_nhds)).const_mul n⁻¹ using 1
  · rfl
  rw [K.pow_add_neg_one n ht]
  field_simp

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_real : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_complex : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.x rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.conditions rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.body rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.result
      rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.integrals rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _
    (List.mem_of_getElem? (i := 0) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    .pow_eq_var_of_power_substitution)) (.var rfl) (by decide))

theorem rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution .real :=
  rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution .complex :=
  rubi01_01_03_06Rule007XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

/-! Rules whose substitution is `y = 1/x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.x rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.conditions rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.body rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.result
      rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.integrals rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl)
    fun env hc v hd => have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd; ⟨hv, .assoc_of_four_factors (.mul_right_swapped
    (.variable_pow_of_reciprocal_substitution K A R hv) (.app2 _ (.app2 _ (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution
    R))) (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var
    rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R))) (.var rfl) (by
    decide))))⟩

theorem rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution .real :=
  rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution .complex :=
  rubi01_01_03_06Rule021XPowerTimesThreeBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction.body rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction.result rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Ho1, Hg2, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H11 H13 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * b * g * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * b * g * (k1 : 𝕜) * (p + 1) = a * b * g * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1))
        ((L.root_of_pos _ Hg1).2)) (hn1)
  have hn3 : a * b * (k1 : 𝕜) * (p + 1) ≠ 0 := by
    rw [show a * b * (k1 : 𝕜) * (p + 1) = a * b * (k1 : 𝕜) * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) ((L.root_of_pos _ Hg1).2)) (hn1)
  refine ⟨⟨⟨⟨H9, hp1.1, hp5.1⟩, hp1.1, hp8.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H13⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx2 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex := rubi01_01_03_06Rule011XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.body rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.result rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Hg2, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10, H11⟩, H12, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := g) (e := (k1 : 𝕜)) (r := g ^ k1) k1 (H1)
      (by ring) (rfl)
  have hp4 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (hz1)
  have hb1 : (g * x) ^ k1 = g ^ k1 * x ^ k1 := by
    rw [show g * x = g * x by ring, mul_zpow]
  have hp6 := L.shift (v := g * x) (e := m + (k1 : 𝕜)) (r := P.pow (g * x) m * (g ^ k1
      * x ^ k1)) 1 k1 H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H11 H13 ⊢
  have hp7 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp9 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp10 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp7.2, hp8.2, hp9.2, hp10.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * g * (m + 1) ≠ 0 := by
    rw [show a * g * (m + 1) = a * g * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : a * g ^ k1 * (m + 1) ≠ 0 := by
    rw [show a * g ^ k1 * (m + 1) = g ^ k1 * a * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero ((zpow_ne_zero k1 H1)) (H2)) (hn1)
  refine ⟨⟨⟨⟨hp6.1, hp1.1, H11⟩, hp1.1, hp10.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, hp1.1, H13⟩,
      hn2⟩, hp3.1, hn3⟩, ?_⟩
  have hx1 : g ^ k1 ≠ 0 := (zpow_ne_zero k1 H1)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hx3 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize g ^ k1 = X3 at *
  generalize P.pow (a + b * X2) p = X4 at *
  generalize P.pow (c + d * X2) q = X5 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real := rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex := rubi01_01_03_06Rule014XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction` where the denominators of the result are not zero. -/
def rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate : CalculusRule := {rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction with
  id := rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction.conditions ++ [.ne (.app2 .add (.app2 .add (.app2 .add (.app2 .add
      (.var "m") (.app2 .mul (.var "n") (.var "p"))) (.app2 .mul (.var "n") (.var "q")))
      (.var "n")) (.int 1)) (.int 0)]}

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.conditions rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.body
        rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.result rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate, rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p,
      env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨k1, rfl⟩, Hg1, Hg2, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H16)
      (by ring) (rfl)
  have hp2 := L.shift (v := g * x) (e := m + 1) (r := P.pow (g * x) m * (g * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := g * x) (e := m + 1 + -1) (r := P.pow (g * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : x ^ (k1 - 1) = x ^ k1
      * x⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜) + -1) (r := x ^ k1
      * x⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (hz1)
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H13 H15 ⊢
  have hp5 := L.shift (v := a + b * x ^ k1) (e := p + 1) (r := P.pow (a + b * x ^ k1) p * (a + b
      * x ^ k1)) 1 1 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * x ^ k1) (e := p + 1 + -1) (r := P.pow (a + b
      * x ^ k1) p) 1 0 H13 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.shift (v := c + d * x ^ k1) (e := q + -1) (r := P.pow (c + d * x ^ k1) q * (c + d
      * x ^ k1)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := c + d * x ^ k1) (e := q + -1 * 1) (r := P.pow (c + d * x ^ k1) q
      * (c + d * x ^ k1)⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : m + p * (k1 : 𝕜) + q
      * (k1 : 𝕜) + (k1 : 𝕜) + 1 ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : b * g * (m + (k1 : 𝕜) * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * g * (m + (k1 : 𝕜) * (p + q + 1) + 1) = b * g * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H4) (H1)) (hn1)
  have hn3 : b * (m + (k1 : 𝕜) * (p + q + 1) + 1) ≠ 0 := by
    rw [show b * (m + (k1 : 𝕜) * (p + q + 1) + 1) = b * (m + p * (k1 : 𝕜) + q
        * (k1 : 𝕜) + (k1 : 𝕜) + 1) by ring]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨⟨⟨H11, hp1.1, H13⟩, hp1.1, hp8.1⟩, hp1.1⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp5.1⟩, hp1.1, H15⟩, hn2⟩,
      hn3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hx2 : c + d * x ^ k1 ≠ 0 := (L.pow.ne_zero _ _ H15)
  have hn4 : m + (k1 : 𝕜) * (p + q + 1) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (g * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize P.pow (a + b * X2) p = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : c + d * X2 = D1 at *
  generalize eD2 : m + (k1 : 𝕜) * (p + q + 1) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real : rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex : rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate.HoldsForAllExponents .complex :=
    rubi01_01_03_06Rule015XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_complex : rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction, rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_real : rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction, rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction_holds_real_integer_exponents : rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "g")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction, rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h1 := h (.ne (.var "g") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_03_06Rule017XPowerTimesTwoBinomialPowersTimesBinomialReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution, rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution_holds_complex : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution, rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution_holds_real : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution, rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate) rfl []
    (by simp [rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitution, rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate]) (by simp)
    rubi01_01_03_06Rule005XPowerTimesThreeBinomialPowersSubstitutionNondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.conditions rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.body rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.result rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c,
      env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨⟨H11, H12, H13⟩, H14, H15⟩, H16, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : P.pow x n ^ (k1 + k2 + k3) = P.pow x n ^ k1 * P.pow x n ^ k2 * P.pow x n ^ k3 := by
    rw [show k1 + k2 + k3 = k1 + k2 + k3 by ring, zpow_add₀ (L.pow_ne H12),
        zpow_add₀ (L.pow_ne H12)]
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n * ((k1 : 𝕜) + (k2 : 𝕜) + (k3 : 𝕜))) (r := P.pow x m
      * (P.pow x n ^ k1 * P.pow x n ^ k2 * P.pow x n ^ k3)) 1 (k1 + k2 + k3) 0 H11 H12
      rfl (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H13) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (by
      rw [show a + b * P.pow x n = (P.pow x n * b + a) by ring, ])
  have hn2 : P.pow x n * d + c ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := c + d * P.pow x n) (e := (k2 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k2) k2 (L.pow.ne_zero _ _ H15)
      (by ring) (by
      rw [show c + d * P.pow x n = (P.pow x n * d + c) by ring, ])
  have hn3 : P.pow x n * f + e ≠ 0 := fun h => (L.pow.ne_zero _ _ H17) (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := e + f * P.pow x n) (e := (k3 : 𝕜)) (r := (P.pow x n
      * f + e) ^ k3) k3 (L.pow.ne_zero _ _ H17)
      (by ring) (by
      rw [show e + f * P.pow x n = (P.pow x n * f + e) by ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H12)
  have hn4 : b + a * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show b + a * (P.pow x n)⁻¹ = ((P.pow x n
        * b + a)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H12))
  have hz2 : P.pow x n ^ (-k1) = (P.pow x n ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := b + a * (P.pow x n)⁻¹) (e := (k1 : 𝕜)) (r := (P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ k1)⁻¹) k1 (hn4)
      (by ring) (by
      rw [show b + a * (P.pow x n)⁻¹ = (P.pow x n * b + a)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k1 = -k1 by ring, hz2])
  have hn5 : d + c * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show d + c * (P.pow x n)⁻¹ = ((P.pow x n
        * d + c)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn2) ((L.pow_ne H12))
  have hz3 : P.pow x n ^ (-k2) = (P.pow x n ^ k2)⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := d + c * (P.pow x n)⁻¹) (e := (k2 : 𝕜)) (r := (P.pow x n
      * d + c) ^ k2 * (P.pow x n ^ k2)⁻¹) k2 (hn5)
      (by ring) (by
      rw [show d + c * (P.pow x n)⁻¹ = (P.pow x n * d + c)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k2 = -k2 by ring, hz3])
  have hn6 : f + e * (P.pow x n)⁻¹ ≠ 0 := by
    rw [show f + e * (P.pow x n)⁻¹ = ((P.pow x n
        * f + e)) / (P.pow x n) by (generalize P.pow x n = X2 at *; field_simp)]
    exact div_ne_zero (hn3) ((L.pow_ne H12))
  have hz4 : P.pow x n ^ (-k3) = (P.pow x n ^ k3)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (L.pow_ne H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp8 := L.pow_eq_of_zpow_eq (v := f + e * (P.pow x n)⁻¹) (e := (k3 : 𝕜)) (r := (P.pow x n
      * f + e) ^ k3 * (P.pow x n ^ k3)⁻¹) k3 (hn6)
      (by ring) (by
      rw [show f + e * (P.pow x n)⁻¹ = (P.pow x n * f + e)
          * P.pow x n ^ (-1 : ℤ) by (generalize P.pow x n = X2 at *; field_simp), mul_zpow,
          ← zpow_mul (P.pow x n), show (-1 : ℤ) * k3 = -k3 by ring, hz4])
  simp only [hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  refine ⟨⟨⟨⟨hp2.1, hp1.1, hp6.1⟩, hp1.1, hp7.1⟩, hp1.1, hp8.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H12))
  have hx3 : P.pow x n ^ k2 ≠ 0 := (zpow_ne_zero k2 (L.pow_ne H12))
  have hx4 : P.pow x n ^ k3 ≠ 0 := (zpow_ne_zero k3 (L.pow_ne H12))
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize X2 ^ k1 = X3 at *
  generalize X2 ^ k2 = X4 at *
  generalize X2 ^ k3 = X5 at *
  generalize (X2 * b + a) ^ k1 = X6 at *
  generalize (X2 * d + c) ^ k2 = X7 at *
  generalize (X2 * f + e) ^ k3 = X8 at *
  field_simp

theorem rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_real : rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_complex : rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting.HoldsForAllExponents .complex := rubi01_01_03_06Rule006XPowerTimesThreeBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ### Corrected rules that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The result has f/g^n for the list's f/e^n, because (g x)^(m + n) = g^n x^n (g x)^m. -/
def rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))))
  result := (.app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f") (.pow (.pow (.var "g") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
  independent := ["g", "m", "a", "b", "n", "p", "c", "d", "q", "e", "f"]
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0))]
  priority := 840
  description := "RUBI 1.1.3.6 #17"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:17" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#17"

theorem rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.conditions rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.body
      rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.result rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f at *
  obtain ⟨⟨⟨hm, hx, hp⟩, -, hq⟩, -⟩ := hF
  have hgx := L.pow.ne_zero _ _ hm
  have hn : P.powDefined (g * x) n := by
    rcases hc with ⟨k, rfl⟩ | hg
    · exact L.pow.int_defined _ k hgx
    · exact pos _ _ _ hg hx
  obtain ⟨hg, he⟩ := L.alg.mul_base g x n hc hn hx
  obtain ⟨hs, he'⟩ := L.alg.add _ _ _ hm hn
  have hg0 := L.pow_ne hg
  refine ⟨⟨⟨⟨hm, hx, hp⟩, hx, hq⟩, ⟨hs, hx, hp⟩, hx, hq⟩, ⟨hg, hg0⟩, ?_⟩
  rw [he', he]
  field_simp

theorem rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_real : rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_of_laws InterpretationLaws.real powDefined_pos_mul_real

theorem rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_complex : rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule019XPowerTimesTwoBinomialPowersTimesBinomialExpansionCorrected_holds_of_laws InterpretationLaws.complex powDefined_pos_mul_complex

/-- The result has f/g^n for the list's f/e^n, because (g x)^(m + n) = g^n x^n (g x)^m. -/
def rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected : CalculusRule where
  id := "integration.rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r")))
  result := (.app2 .add (.app2 .mul (.var "e") (.var "I1")) (.app2 .mul (.app2 .mul (.var "f") (.pow (.pow (.var "g") (.var "n")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))))))]
  independent := ["g", "m", "a", "b", "n", "p", "c", "d", "q", "e", "f", "r"]
  conditions := [.or (.int (.var "n")) (.gt (.var "g") (.int 0))]
  priority := 850
  description := "RUBI 1.1.3.6 #18"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:18" "1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m#18"

theorem rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (pos : ∀ u v p, I.lt 0 u → P.powDefined v p → P.powDefined (u * v) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.conditions rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.body
      rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.result rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q, env "e" = e, env "f" = f, env "r" = r at *
  obtain ⟨⟨⟨hm, hx, hp⟩, -, hq⟩, -, hr⟩ := hF
  have hgx := L.pow.ne_zero _ _ hm
  have hn : P.powDefined (g * x) n := by
    rcases hc with ⟨k, rfl⟩ | hg
    · exact L.pow.int_defined _ k hgx
    · exact pos _ _ _ hg hx
  obtain ⟨hg, he⟩ := L.alg.mul_base g x n hc hn hx
  obtain ⟨hs, he'⟩ := L.alg.add _ _ _ hm hn
  have hg0 := L.pow_ne hg
  have hE := L.pow.ne_zero _ _ hr
  have hr1 := L.shift 1 (-1) hr rfl (e := r + -1 * 1) (by push_cast; ring) rfl
  refine ⟨⟨⟨⟨⟨hm, hx, hp⟩, hx, hq⟩, hx, hr1.1⟩, ⟨⟨hs, hx, hp⟩, hx, hq⟩, hx, hr1.1⟩, ⟨hg, hg0⟩, ?_⟩
  rw [he', he, hr1.2, zpow_one, zpow_neg_one]
  linear_combination (P.pow (g * x) m * P.pow (a + b * P.pow x n) p * P.pow (c + d * P.pow x n) q *
    P.pow (e + f * P.pow x n) r) * (mul_inv_cancel₀ hE +
      f * P.pow x n * (e + f * P.pow x n)⁻¹ * mul_inv_cancel₀ hg0)

theorem rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_real : rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.HoldsForAllExponents .real :=
  rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_of_laws InterpretationLaws.real powDefined_pos_mul_real

theorem rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_complex : rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected.HoldsForAllExponents .complex :=
  rubi01_01_03_06Rule020XPowerTimesThreeBinomialPowersExpansionCorrected_holds_of_laws InterpretationLaws.complex powDefined_pos_mul_complex

end

end OSR.Rubi
