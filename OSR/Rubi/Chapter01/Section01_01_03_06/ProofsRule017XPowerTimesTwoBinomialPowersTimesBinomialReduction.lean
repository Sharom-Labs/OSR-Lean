module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_01_03_06.Lemmas
import OSR.Rubi.Chapter01.Section01_01_03_06.ProofsRules026To039OfXPower
import OSR.Toolkit.BinomialProducts
import OSR.Toolkit.IntegerLiterals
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
open Lean.Parser.Tactic
local syntax "binSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| binSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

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

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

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

end

/-! Rules whose substitution is `y = 1/x`. -/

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
