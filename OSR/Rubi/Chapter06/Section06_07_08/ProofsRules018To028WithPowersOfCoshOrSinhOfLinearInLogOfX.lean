module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.MiscellaneousHyperbolic
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Syntax

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.8: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- `rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion`, stated through its shared definition. -/
def rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion : CalculusRule := { Toolkit.logarithmPowerTimesSinhOfLogarithmRule with
  id := "integration.rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansion"
  conditions := Toolkit.logarithmPowerTimesSinhOfLogarithmRule.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "q") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] }

/-- `rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion`, stated through its shared definition. -/
def rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion : CalculusRule := { Toolkit.logarithmPowerTimesCoshOfLogarithmRule with
  id := "integration.rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansion"
  conditions := Toolkit.logarithmPowerTimesCoshOfLogarithmRule.conditions ++
    [.ne (.var "h") (.int 0), .ne (.var "f") (.int 0), .ne (.var "g") (.int 0), .ne (.var "m") (.int 0), .ne (.var "q") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "n") (.int 0)] }

end

section
open OSR OSR.Calculus

theorem Section06_07_08.hyperbolicOfLogarithmExpansion_real (sh : Bool) : Toolkit.HyperbolicOfLogarithmExpansion FieldInterpretation.real sh := by
  intro a b d y k e pos
  change 0<y at pos
  have posE := Toolkit.exp_mul_add_mul_log_eq_zpow_real a b d y k e pos
  have negE := Toolkit.exp_mul_add_mul_log_eq_zpow_real a b (-d) y (-k) (by push_cast;linear_combination -e) pos
  simp only [neg_mul,mul_neg] at negE
  cases sh <;> simp only [FieldInterpretation.real,Bool.false_eq_true,ite_false,ite_true,Toolkit.negatedIfValue,neg_mul,
    Real.sinh_eq,Real.cosh_eq] <;> rw [posE,negE] <;> ring

theorem Section06_07_08.hyperbolicOfLogarithmExpansion_complex (sh : Bool) : Toolkit.HyperbolicOfLogarithmExpansion FieldInterpretation.complex sh := by
  intro a b d y k e nz
  change y≠0 at nz
  have posE := Toolkit.exp_mul_add_mul_log_eq_zpow_complex a b d y k e nz
  have negE := Toolkit.exp_mul_add_mul_log_eq_zpow_complex a b (-d) y (-k) (by push_cast;linear_combination -e) nz
  simp only [neg_mul,mul_neg] at negE
  cases sh <;> simp only [FieldInterpretation.complex,Bool.false_eq_true,ite_false,ite_true,Toolkit.negatedIfValue,neg_mul,
    Complex.sinh,Complex.cosh] <;> rw [posE,negE] <;> ring

/-- `rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate`, stated through its shared definition. -/
def rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate : CalculusRule := { Toolkit.logarithmPowerTimesSinhOfLogarithmRuleNondegenerate with id := "integration.rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate" }

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.Holds .real := by
  show Toolkit.logarithmPowerTimesSinhOfLogarithmRuleNondegenerate.Holds .real
  exact Toolkit.hyperbolic_of_logarithm_expansion_holds .real true (Section06_07_08.hyperbolicOfLogarithmExpansion_real true) (fun _ h => h.ne')

/-- `rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate`, stated through its shared definition. -/
def rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate : CalculusRule := { Toolkit.logarithmPowerTimesCoshOfLogarithmRuleNondegenerate with id := "integration.rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate" }

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.Holds .real := by
  show Toolkit.logarithmPowerTimesCoshOfLogarithmRuleNondegenerate.Holds .real
  exact Toolkit.hyperbolic_of_logarithm_expansion_holds .real false (Section06_07_08.hyperbolicOfLogarithmExpansion_real false) (fun _ h => h.ne')

theorem rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_08Rule027PowerOfLinearInLogOfXPowerTimesSinhOfLinearInLogOfXPowerExpansionNondegenerate.Holds .complex := by
  show Toolkit.logarithmPowerTimesSinhOfLogarithmRuleNondegenerate.Holds .complex
  exact Toolkit.hyperbolic_of_logarithm_expansion_holds .complex true (Section06_07_08.hyperbolicOfLogarithmExpansion_complex true) (fun _ h => h)

theorem rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate_holds_complex_integer_exponents : rubi06_07_08Rule028PowerOfLinearInLogOfXPowerTimesCoshOfLinearInLogOfXPowerExpansionNondegenerate.Holds .complex := by
  show Toolkit.logarithmPowerTimesCoshOfLogarithmRuleNondegenerate.Holds .complex
  exact Toolkit.hyperbolic_of_logarithm_expansion_holds .complex false (Section06_07_08.hyperbolicOfLogarithmExpansion_complex false) (fun _ h => h)

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "e") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.app1 .sinh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app1 .cosh (.app2 .mul (.var "d") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)]
  priority := 9832
  description := "RUBI 6.7.8 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p:16" "6 Hyperbolic functions/6.7 Miscellaneous/6.7.8 u hyper(a+b log(c x^n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
local macro "trigLeaf" : tactic =>
  `(tactic| first | assumption | omega | (right; omega) | (left; assumption) | (intro h; exfalso; omega) | (intro h; apply_assumption <;> omega) | (left; solve_by_elim (maxDepth := 3) [And.intro]) | (intro h; solve_by_elim (maxDepth := 3) [And.intro]))
local macro "trigDomain" : tactic =>
  `(tactic| ((repeat' apply And.intro) <;> trigLeaf))
local macro "castExponent" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1))
local macro "negativeDomain" h:term : tactic =>
  `(tactic| first | assumption | (exfalso; omega) | (apply $h; omega))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.body rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.result rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.integrals
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real _ (leftSummandOrSelfOfSum rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.result) (rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.integrals[0]!.2) (leftFactorOfLastSummandOrOne rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hc t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  rcases hp : FieldInterpretation.real.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, hp] at h
  have ep := (FieldInterpretation.real.toInt?_eq _ _).mp hp
  have intN3 : FieldInterpretation.real.toInt? (-3:ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN2 : FieldInterpretation.real.toInt? (-2:ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intN1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0:ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1:ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2:ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3:ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4:ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (1))) = some (m + 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? (((env "m" + (1)) + (-1))) = some m :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u2 : FieldInterpretation.real.toInt? ((env "p" + (-1))) = some (p - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "n" + (-1))) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "p" + -1)) = some (p - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u5 : FieldInterpretation.real.toInt? (((env "p" + -1) + (-1))) = some (p - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have u6 : FieldInterpretation.real.toInt? ((env "p" + -2)) = some (p - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [ep]; castExponent)
  have g1 := hc (.gt (.var "p") (.int 1)) (by simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g1
  have G1 : ((1):ℤ) < p := by
    change ((1):ℝ) < env "p" at g1
    rw [ep] at g1
    exact_mod_cast g1
  have g2 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g2
  have g3 := hc (.ne (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "d") (.int 2))) (.var "e")) (.pow (.var "n") (.int 2))) (.pow (.var "p") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.app2 .add (.var "m") (.int 1)) (.int 2)))) (.int 0)) (by simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at g3
  have hd := hF.self_of_nhds
  trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6] at hd
  have dm : m<0 → ((env "e"*t))≠0 := by trigSimp [ne_eq, mul_eq_zero] at hd ⊢; tauto
  have dt : n<0 → t ≠ 0 := by clear * - hd; tauto
  have logPos : 0 < env "c"*t^n := by change FieldInterpretation.real.lnDefined _; clear * - hd; tauto
  have negm0 : m<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm0 : ((env "e"*t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (negm0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm0 posm0
  have negm1 : (m + 1)<0 → ((env "e"*t))≠0 := by intro h; apply dm; omega
  have posm1 : ((env "e"*t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (negm1 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negm1 posm1
  have negn0 : n<0 → (t)≠0 := by intro h; apply dt; omega
  have posn0 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (negn0 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at negn0 posn0
  have hclog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).1
  have hnlog := (mul_ne_zero_iff.mp (ne_of_gt logPos)).2
  have hlnOk : DerivativeLaws.real.lnOk (env "c"*t^n) := logPos
  have src0 : m<0 → ((env "e" * t)) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd0S4 : m<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S4 : ((env "e" * t))≠0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (nd0S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S4 od0S4
  have nd0S5 : (m + 1)<0 → ((env "e" * t))≠0 := by
    intro h
    negativeDomain src0
  have od0S5 : ((env "e" * t))≠0 ∨ 0 ≤ (m + 1) := by by_cases h : (m + 1)<0; exact Or.inl (nd0S5 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd0S5 od0S5
  have src1 : p<0 → (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd1S2 : (p - 2)<0 → (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S2 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 2) := by by_cases h : (p - 2)<0; exact Or.inl (nd1S2 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S2 od1S2
  have nd1S3 : (p - 1)<0 → (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S3 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ (p - 1) := by by_cases h : (p - 1)<0; exact Or.inl (nd1S3 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S3 od1S3
  have nd1S4 : p<0 → (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 := by
    intro h
    negativeDomain src1
  have od1S4 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))≠0 ∨ 0 ≤ p := by by_cases h : p<0; exact Or.inl (nd1S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd1S4 od1S4
  have src2 : n<0 → (t) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero] at hd ⊢
    clear * - hd
    tauto
  have nd2S4 : n<0 → (t)≠0 := by
    intro h
    negativeDomain src2
  have od2S4 : (t)≠0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (nd2S4 h); exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero] at nd2S4 od2S4
  have sinhDef (x : ℝ) : FieldInterpretation.real.fnDefined .sinh x := trivial
  have coshDef (x : ℝ) : FieldInterpretation.real.fnDefined .cosh x := trivial
  clear hc hF
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigObligation (trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef])
  · trigSimp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, hp, intN3, intN2, intN1, int0, int1, int2, int3, int4, u0, u1, u2, u3, u4, u5, u6, sinhDef, coshDef, derivativeExpr]
    have sM : (env "e"*t)^(m+1) = (env "e"*t)^m*(env "e"*t) := by
      apply zpow_succ_eq_zpow_mul_self
      by_cases h : m<0; exact Or.inl (dm h); exact Or.inr (by omega)
    simp only [sM]
    have weight := cast_succ_mul_zpow_succ t (n-1)
    rw [show n-1+1=n by omega, ← en] at weight
    have sP0 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1) = (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2)*(FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-2+1=p-1 by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) (p-2) (Or.inr (by omega))
    have sP1 : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^p = (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-1)*(FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) := by
      simpa only [show p-1+1=p by omega] using zpow_succ_eq_zpow_mul_self (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n))))))))) (p-1) (Or.inr (by omega))
    have hyp : (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^2 - (FieldInterpretation.real.fn .sinh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^2 = 1 := Real.cosh_sq_sub_sinh_sq _
    simp only [sP1,sP0]
    generalize (FieldInterpretation.real.fn .cosh ((env "d" * (env "a" + (env "b" * FieldInterpretation.real.ln ((env "c" * ((t) ^ (n)))))))))^(p-2) = P
    generalize (env "e"*t)^m = M
    generalize t^(n-1) = N0 at weight ⊢
    generalize t^n = N at hnlog logPos weight hyp ⊢
    have hE : env "e" ≠ 0 := by intro he; simp [he] at g3
    have hD : env "d"^2 * env "b"^2 * env "p"^2 * env "n"^2 + -(env "m"+1)^2 ≠ 0 := by intro h; apply g2; linear_combination h
    field_simp
    field_simp [hE,hD]
    clear * - weight hyp
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.8 #16: lowering `p` by 2. -/
theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (lc : LogDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.body rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, ⟨⟨hb2, hb3⟩, hb4⟩, hb5⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := lc.ln_ne _ hb3.self_of_nhds
  have hb50 := K.ne_zero _ _ hb5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-2)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow x n))))
    (p + (-1)) :=
    hb5.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow x n))) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow v n))))
    hb5.self_of_nhds (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => e * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.sinh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow v n))))
    hd3.self_of_nhds (hasDerivAt_fun_comp (f := fun v => d * (a + b * I.ln (c * P.pow v n))) (fc.cosh _)
    ((((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hb3.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _).const_mul _)))).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = P.pow
    (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp2 : P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = P.pow
    (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) p /
    (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hb50 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hb50)).symm
  have hp3 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hb1 hb2 hb3 hb4 hb5 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-1)) = W1 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) (p + (-2)) = W2 at *
  generalize P.pow (I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n)))) p = W3 at *
  have hsc3 := fc.hsq (d * (a + b * I.ln (c * P.pow t n)))
  generalize I.fn UnaryOperation.sinh (d * (a + b * I.ln (c * P.pow t n))) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d * (a + b * I.ln (c * P.pow t n))) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (e * t) m = W5 at *
  generalize P.pow t n = W6 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : b ^ 2 * d ^ 2 * n ^ 2 * p ^ 2 + -(m + 1) ^ 2 = w1 at *
  generalize hw2 : b ^ 2 * d ^ 2 * e * n ^ 2 * p ^ 2 + -(e * (m + 1) ^ 2) = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real LogDerivativeLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
