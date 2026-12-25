module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules001To032
public import OSR.Toolkit.LogarithmProducts
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:3"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "m")) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .eq (.var "r") (.var "n"),
    .ne (.var "n") (.int 0)]
  priority := 19647
  description := "RUBI 3.1.4 #3"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:3" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#3"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.body (rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.integrals[0]!).2 (rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions[0]! ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate])
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0
  have g2 := hc _ (show rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions[2]! ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate])
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g2
  have g4 := hc _ (show rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions[4]! ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate])
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g4
  have g5 := hc _ (show rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions[5]! ∈ rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate])
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g5
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,g4,hn] at H
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,g4,hp] at H
  have ep := (intValue?_eq_some_iff _ _).mp hp
  rcases hq : intValue? (env "q") with _ | kq
  · have H := hF.self_of_nhds
    rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,g4,hq] at H
  have eq := (intValue?_eq_some_iff _ _).mp hq
  have eM : env "m"=((kn-1:ℤ):ℝ) := by rw [g0,g4,en]; push_cast; ring
  have hm := (intValue?_eq_some_iff _ _).mpr eM
  have kpp : 0 < kp := by rw [ep] at g2; exact_mod_cast g2
  have ht := hF.self_of_nhds
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, Defined,eval,FieldInterpretation.real,g4,hn,hp,hq,hm] at ht
  have t0 : t ≠ 0 := by
    intro hz; subst t
    have nn : kn ≠ 0 := by intro h; simp [h] at en; contradiction
    simp [zero_zpow kn nn] at ht
  have df : kn-1<0 → env "f"≠0 := by
    intro h hz; simp [hz] at ht; omega
  have lpos : 0 < env "c"*t^kn := by tauto
  have nl : ∀ᶠ u in 𝓝 (t^kn), 0 < env "c"*u :=
    (continuousAt_const.mul continuousAt_id).eventually (lt_mem_nhds lpos)
  have nq : kq<0 → ∀ᶠ u in 𝓝 (t^kn), env "d"+env "e"*u≠0 :=
    fun h => (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).eventually_ne (show env "d"+env "e"*t^kn≠0 by tauto)
  have ng : ∀ᶠ w in 𝓝 t, w≠0 := continuousAt_id.eventually_ne t0
  have du := hasDerivAt_zpow kn t (Or.inl t0)
  rnorm [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,g4,im,hm,hn,hp,hq]
  refine ⟨⟨fun h => df (by omega),g5⟩, fun _ => ng, ⟨nq,nl,fun h => by omega⟩, _,du, ?_⟩
  rw [mul_zpow, ←en]
  generalize env "f"^(kn-1) = A
  generalize t^(kn-1) = B
  generalize (env "d"+env "e"*t^kn)^kq = D
  generalize (env "a"+env "b"*Real.log (env "c"*t^kn))^kp = L
  field_simp [g5]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05 with non-degeneracy conditions (numerically checked) -/
def rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:4"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.var "f") (.var "m")) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .or (.int (.var "m")) (.gt (.var "f") (.int 0)),
    .eq (.var "r") (.var "n"),
    .ne (.var "n") (.int 0)]
  priority := 19325
  description := "RUBI 3.1.5 #4"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:4" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#4"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- The two RUBI section entries have definitionally identical OSR statements. -/
theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.Holds .real := rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="n" ∨ s="f" then 1 else if s="r" then -1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[d, f, Add[m, 1]], 0]; NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9076
  description := "rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[d, f, Add[m, 1]], 0]; NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:2" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#2"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate rfl rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate] at hi
    subst i
    rfl

def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment (s : String) : ℂ := if s="b" ∨ s="c" ∨ s="d" ∨ s="n" ∨ s="f" then 1 else if s="r" then -1 else 0

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3 with NeQ[Multiply[d, f, Add[m, 1]], 0]; NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:3"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 9090
  description := "rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3 with NeQ[Multiply[d, f, Add[m, 1]], 0]; NeQ[Multiply[d, Add[m, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:3" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#3"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment := by
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate rfl rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := p.1 * p.2 + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (-1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate] at hi
    subst i
    rfl

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
set_option linter.unusedSimpArgs false

theorem Section03_01_04.complex_zpow_add_one (A : ℂ) (k : ℤ) (h : A ≠ 0 ∨ 0 ≤ k) : A^(k+1) = A^k * A := by
  rcases h with h | h
  · exact zpow_add_one₀ h k
  · lift k to ℕ using h
    rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, zpow_natCast, pow_succ]

theorem Section03_01_04.mul_div_cancel_of_monomial_ne_zero (c t : ℂ) (j : ℤ) (h : c*t^j ≠ 0) : t*((j:ℂ)/t)=j := by
  by_cases ht : t = 0
  · subst t
    by_cases hj : j = 0
    · simp [hj]
    · simp [zero_zpow j hj] at h
  · field_simp

def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate with
  id := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions ++ [Toolkit.constantLogTerm] }

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env guards t hF
  have hc : ∀ g ∈ rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex env := fun g hg => guards g (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase, hg])
  have guard := guards Toolkit.constantLogTerm (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase])
  simp [Toolkit.constantLogTerm,Condition.Holds,Defined,eval,FieldInterpretation.complex] at guard
  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel0 : env "m" + env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkr, hkn] at h
  have hm : env "m" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℂ) := (intValue?_eq_some_iff _ _).1 hkq
  have hr : env "r" = (r : ℂ) := (intValue?_eq_some_iff _ _).1 hkr
  have hn : env "n" = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hkn
  have hrel : (k : ℂ) + (r : ℂ) * ((l : ℂ) + 1) + 1 = 0 := by rw [← hm, ← hr, ← hq]; exact hrel0
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      ((k < 0 → ¬env "f" = 0 ∧ ¬w = 0) ∧ (r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ env "c" * w ^ j ≠ 0 := by
    intro w h
    simpa [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkq, hkr, hkn] using h
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, hkr, e2]
    exact ⟨h1, h2, fun h => h3 (by omega)⟩
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1]
    grind
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hk0, hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, hkr, e2]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Complex.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, hkm, hkq, hkr, hkn]
    set u1 := (env "d" * env "f" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "d" * (env "m" + 1))⁻¹ with hu2_def
    have hU1 : env "d" * env "f" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "d" * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Complex.log (env "c" * w ^ j)) * u1 + -1 * env "b" * env "n" * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.complex, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1, hu1_def, hu2_def]
    rw [hfun, hEF]
    have hz : (env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℂ) * t ^ (r - 1) * t = (r : ℂ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← Section03_01_04.complex_zpow_add_one _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Complex.log (env "c" * w ^ j))) (env "b" * ((j : ℂ) / t)) t :=
      by
        rcases guard with hb | hz
        · simpa [hb] using hasDerivAt_const t (env "a")
        · have hj : j = 0 := by exact_mod_cast (hz.symm.trans hn).symm
          simpa [hj] using hasDerivAt_const t (env "a" + env "b"*Complex.log (env "c"))
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℂ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "f"))
    have hin : HasDerivAt (fun w => (env "d" + env "e" * w ^ r)) (env "e" * ((r : ℂ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine ((((hFd.mul hDd).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Section03_01_04.complex_zpow_add_one _ _ hz0, Section03_01_04.complex_zpow_add_one _ _ hDz0]
    have htX := Section03_01_04.mul_div_cancel_of_monomial_ne_zero _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Complex.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℂ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hq, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V) * ((env "a" + env "b" * Lg + (env "d" + env "e" * Tr) * env "b" * (j : ℂ) * u2) * hU1 -
      ((env "d" + env "e" * Tr) * env "b" * (j : ℂ) * env "f" * u1) * hU2 +
      ((env "a" + env "b" * Lg) * env "f" * u1 * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * env "f" * u1 * ((l : ℂ) + 1) * env "e") * key +
      ((env "d" + env "e" * Tr) * env "b" * env "f" * u1) * htX)

def rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase : CalculusRule := { rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate with
  id := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions ++ [Toolkit.constantLogTerm] }

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.Holds .complex := rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents

end

section
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws_integer_exponents {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : FieldInterpretation K) (opened : IsOpen {v | I.lnDefined v}) : rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.HoldsIn I := by
  intro env guards t source
  have neg : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by simp)
  have cond := guards _ (show rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.conditions[0]! ∈ rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.conditions by simp [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution])
  norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, Condition.Holds, Defined, eval, neg] at cond
  obtain ⟨enn, j, hj⟩ := cond
  have origin := source.self_of_nhds
  norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, Defined, eval, neg] at origin
  obtain ⟨⟨⟨n, hn, _⟩, hlog⟩, ⟨r, hr, _⟩, ht, hden⟩ := origin
  simp only [hn,hr] at hlog hden
  have nval := (I.toInt?_eq _ _).1 hn
  have rval := (I.toInt?_eq _ _).1 hr
  have jval := (I.toInt?_eq _ _).1 hj
  have nz : (n : K) ≠ 0 := nval ▸ enn
  have product : r = n*j := by
    rw [nval,rval] at jval
    field_simp [nz] at jval
    exact_mod_cast (show (r:K) = (n:K)*(j:K) by linear_combination jval)
  have fibre : (t^n)^j = t^r := by rw [← zpow_mul, product]
  have htn : t^n ≠ 0 := zpow_ne_zero n ht
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, List.mem_singleton] at hi
    subst i
    refine ⟨?_, ?_⟩
    · filter_upwards [source] with v hv
      norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, Defined, eval, neg, hn] at hv ⊢
      tauto
    · have hln : ∀ᶠ u in 𝓝 (t^n), I.lnDefined (env "c" * u) :=
        (show ContinuousAt (fun u : K => env "c" * u) (t^n) by fun_prop)
          (opened.mem_nhds hlog)
      have hd : ∀ᶠ u in 𝓝 (t^n), env "d" + env "e" * u^j ≠ 0 :=
        ((hasDerivAt_zpow j (t^n) (Or.inl htn)).continuousAt.const_mul _ |>.const_add _).eventually_ne (by rwa [fibre])
      change ∀ᶠ u in 𝓝 (substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t), Defined I (Function.update env "x" u) rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals[0]!.2
      have center : substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t = t^n := by
        norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution,substitutedValueAt,eval,hn]
      rw [center]
      filter_upwards [hln, hd, (isOpen_ne.mem_nhds htn)] with u hlog' hden' hu
      norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution,Defined,eval,neg,hn,hj,enn,hlog',hu,hden']
  · intro Φ hΦ
    have d := hΦ _ (show rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals[0]! ∈ rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals by simp [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution])
    change HasDerivAt (Φ "I1") (eval I (Function.update env "x" (substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t)) rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.integrals[0]!.2) (substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t) at d
    have center : substitutedValueAt I env rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs "x" "I1" t = t^n := by norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution,substitutedValueAt,eval,hn]
    rw [center] at d
    norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, eval, neg, hj, fibre] at d
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, assignmentWithSubstitutedIntegralValues, Defined, eval, neg, enn]
    · change HasDerivAt (fun v => eval I (assignmentWithSubstitutedIntegralValues I env ["I1"] rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.substs Φ "x" v) rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.result) (eval I (Function.update env "x" t) rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.body) t
      norm_num [rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, neg, hn, hr]
      convert ((d.comp t (hasDerivAt_zpow n t (Or.inl ht))).const_mul (env "n")⁻¹) using 1
      · rw [nval]
        rfl
      · rw [nval]
        simpa [mul_inv_rev] using (Toolkit.logarithm_substitution_scale_identity (env "a" + env "b" * I.ln (env "c" * t^n)) _ t n ht nz hden).symm

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_real_integer_exponents : rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.Holds .real := rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws_integer_exponents .real isOpen_Ioi

theorem rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_complex_integer_exponents : rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution.Holds .complex := rubi03_01_04Rule010LinearInLogOfXPowerOverProductOfXAndBinomialSubstitution_holds_of_laws_integer_exponents .complex isOpen_ne

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def Section03_01_04.provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

def rubi01_04_01Rule050FunctionTimesBinomialPowerRewritingCopy : CalculusRule where
  id := "integration.release4173_1_4_1_r50"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:50"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.var "p")) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q")))))]
  conditions := [.ge (.var "a") (.int (0))]
  independent := ["a", "b", "c", "n", "p", "q", "u"]
  priority := 2081
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#50", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule067FunctionTimesPowerOfTwoBinomialPowersRewritingCopy : CalculusRule where
  id := "integration.release4173_1_4_1_r67"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:67"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.var "u") (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "q")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "n", "p", "q", "r", "u"]
  priority := 2095
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#67", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_01Rule077FunctionTimesTwoBinomialPowersRewritingCopy : CalculusRule where
  id := "integration.release4173_1_4_1_r77"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m:77"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "r"))) (.var "p")) (.pow (.app2 .mul (.var "f") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "s"))) (.var "q"))) (.pow (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "q") (.var "s")))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "q") (.var "s")))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q", "r", "s", "u"]
  priority := 2105
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.1 Algebraic function simplification.m#77", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_03Rule011OneOverProductOfLinearAndTwoSqrtsOfQuadraticBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_1_4_3_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "b") (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1))))), ("I2", (.app2 .mul (.var "x") (.pow (.app2 .mul (.app2 .mul (.app2 .add (.pow (.var "a") (.int (2))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int (2)))) (.pow (.var "x") (.int (2))))) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (2))))) (.int (2)))) (.app2 .root (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.int (2))))) (.int (2)))) (.int (-1)))))]
  conditions := []
  independent := ["a", "b", "c", "d", "e", "f"]
  priority := 2598
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi01_04_03Rule033TwoPolynomialPowersTimesSqrtOfSumOfXPowerAndSqrtQuarticBinomialExpansionCopy : CalculusRule where
  id := "integration.release4173_1_4_3_r33"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m:33"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.app2 .mul (.var "b") (.pow (.var "x") (.int (2)))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "e") (.pow (.var "x") (.int (4))))) (.int (2)))) (.int (2)))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "e") (.pow (.var "x") (.int (4))))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.int (1)) (.app2 .mul (.int (-1)) (.var "ImaginaryI"))) (.pow (.int (2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .add (.int (1)) (.var "ImaginaryI")) (.pow (.int (2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .root (.var "a") (.int (2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "ImaginaryI")) (.var "b")) (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .root (.app2 .add (.app2 .root (.var "a") (.int (2))) (.app2 .mul (.app2 .mul (.var "ImaginaryI") (.var "b")) (.pow (.var "x") (.int (2))))) (.int (2))) (.int (-1)))))]
  conditions := [.eq (.var "e") (.pow (.var "b") (.int (2))), .gt (.var "a") (.int (0))]
  independent := ["ImaginaryI", "a", "b", "c", "d", "e", "m"]
  priority := 2618
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "1 Algebraic functions/1.4 Miscellaneous/1.4.3 Miscellaneous algebraic functions.m#33", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi02_01Rule012LinearPowerTimesPowerOfBinomialInExpExpansionCopy : CalculusRule where
  id := "integration.release4173_2_1_r12"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m:12"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int (1)) (.pow (.var "a") (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.app2 .add (.var "p") (.int (1)))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))) (.var "p"))))]
  conditions := [.int (.var "p"), .gt (.int (0)) (.var "p"), .int (.var "m"), .gt (.var "m") (.int (0))]
  independent := ["F", "a", "b", "c", "d", "e", "f", "g", "m", "n", "p"]
  priority := 2676
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p.m#12", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi02_03Rule018LinearPowerTimesExpOfBinomialInLinearReductionCopy : CalculusRule where
  id := "integration.release4173_2_3_r18"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:2 Exponentials/2.3 Miscellaneous exponentials.m:18"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1)))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int (1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app1 .ln (.var "F"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n")))) (.pow (.var "F") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")))))))]
  conditions := [.int (.app2 .mul (.app2 .mul (.int (2)) (.app2 .add (.var "m") (.int (1)))) (.pow (.var "n") (.int (-1)))), .gt (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.var "n") (.int (-1)))) (.int (0)), .gt (.int (5)) (.app2 .mul (.app2 .add (.var "m") (.int (1))) (.pow (.var "n") (.int (-1)))), .int (.var "n"), .or (.gt (.var "n") (.int (0))) (.gt (.var "n") (.var "m")), .or (.gt (.var "n") (.int (0))) (.gt (.int (0)) (.var "n")), .or (.gt (.app2 .add (.var "m") (.int (1))) (.var "n")) (.gt (.var "n") (.var "m")), .or (.gt (.app2 .add (.var "m") (.int (1))) (.var "n")) (.gt (.int (0)) (.var "n"))]
  independent := ["F", "a", "b", "c", "d", "m", "n"]
  priority := 2701
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "2 Exponentials/2.3 Miscellaneous exponentials.m#18", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.1 (a+b log(c x^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))))]
  conditions := [.gt (.var "p") (.int (0)), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 2793
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_1_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.1 (a+b log(c x^n))^p.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int (1))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (1)) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int (1)))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.int (1)))))]
  conditions := [.gt (.int (-1)) (.var "p"), .int (.app2 .mul (.int (2)) (.var "p"))]
  independent := ["a", "b", "c", "n", "p"]
  priority := 2794
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.1 (a+b log(c x^n))^p.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_03Rule003BinomialPowerTimesLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_3_r3"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:3"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int (1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.var "d") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int (1)))))]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int (1)))) (.int (1))) (.int (0))]
  independent := ["a", "b", "c", "d", "e", "n", "q", "r"]
  priority := 2812
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#3", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_03Rule008PowerOfLinearInLogOfXPowerOverLinearSquaredReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_3_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  conditions := [.gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  priority := 2816
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_3_r11"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m:11"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (2)) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int (2)) (.var "q")) (.int (1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.var "q"))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int (2))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  conditions := [.gt (.var "q") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "n", "q"]
  priority := 2819
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.3 (d+e x^r)^q (a+b log(c x^n))^p.m#11", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_04Rule032TwoLinearPowersTimesPowerOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_4_r32"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m:32"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.var "q") (.int (1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .add (.var "q") (.int (1))) (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int (1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.var "x") (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int (2))) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0)), .gt (.int (-1)) (.var "q")]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "q"]
  priority := 2859
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#32", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_05Rule034TwoPowersOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_5_r34"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:34"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "q")) (.var "r")) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .int (.var "q"), .gt (.var "q") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "p", "q", "r"]
  priority := 2892
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#34", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_01_05Rule039XPowerTimesTwoPowersOfLinearInLogOfXPowerReductionCopy : CalculusRule where
  id := "integration.release4173_3_1_5_r39"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m:39"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.app2 .add (.var "m") (.int (1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "q")) (.var "r")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .add (.var "m") (.int (1))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int (1))))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f") (.pow (.var "x") (.var "r")))))) (.var "q"))))]
  conditions := [.int (.var "p"), .gt (.var "p") (.int (0)), .int (.var "q"), .gt (.var "q") (.int (0)), .ne (.var "m") (.int (-1))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "p", "q", "r"]
  priority := 2897
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#39", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_03Rule009PowerOfLinearInLogOfLinearPowerOverLinearSquaredReductionCopy : CalculusRule where
  id := "integration.release4173_3_3_r9"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m:9"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (2))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int (0)), .gt (.var "p") (.int (0))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p"]
  priority := 2927
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#9", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_02_01Rule001PowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearReductionCopy : CalculusRule where
  id := "integration.release4173_3_2_1_r1"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m:1"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "n")) (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "n", "p"]
  priority := 3019
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#1", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_02_01Rule002PowerOfLinearInLogOfTwoLinearPowersReductionCopy : CalculusRule where
  id := "integration.release4173_3_2_1_r2"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m:2"
  x := "x"
  shape := .antiderivRec
  body := (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p"))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.var "p"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "B") (.var "n")) (.var "p")) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.pow (.var "b") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n")) (.int (-1))))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int (1))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int (0)), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "p"), .gt (.var "p") (.int (0))]
  independent := ["A", "B", "a", "b", "c", "d", "e", "mn", "n", "p"]
  priority := 3020
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#2", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi03_02_03Rule008LinearPowerTimesPowerOfLogOfPowerOfTwoLinearPowersReductionCopy : CalculusRule where
  id := "integration.release4173_3_2_3_r8"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m:8"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.var "s"))) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I1")))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "q")) (.var "r")) (.var "s")) (.pow (.app2 .mul (.var "h") (.app2 .add (.var "m") (.int (1)))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.int (-1))))), ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.app2 .add (.var "m") (.int (1)))) (.pow (.app1 .ln (.app2 .mul (.var "e") (.pow (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "q"))) (.var "r")))) (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.int (1)))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .int (.var "s"), .gt (.var "s") (.int (0)), .ne (.var "m") (.int (-1))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "m", "p", "q", "r", "s"]
  priority := 3068
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "3 Logarithms/3.2.3 u log(e (f (a+b x)^p (c+d x)^q)^r)^s.m#8", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

def rubi09_03Rule065FunctionTimesTwoBinomialPowersRewritingCopy : CalculusRule where
  id := "integration.release4173_9_3_r65"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:9 Miscellaneous/9.3 Miscellaneous integration rules.m:65"
  x := "x"
  shape := .antiderivRec
  body := (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "m")))) (.var "p")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.pow (.var "x") (.app2 .mul (.var "m") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.var "u") (.pow (.var "x") (.app2 .mul (.var "m") (.var "p")))))]
  conditions := [.eq (.app2 .add (.var "a") (.var "d")) (.int (0)), .eq (.app2 .add (.var "b") (.var "c")) (.int (0)), .eq (.app2 .add (.var "m") (.var "n")) (.int (0)), .eq (.app2 .add (.var "p") (.var "q")) (.int (0))]
  independent := ["a", "b", "c", "d", "m", "n", "p", "q", "u"]
  priority := 7372
  description := "Integrate the release rule as printed under its source conditions."
  provenance := {method := .derived, sources := [{name := "Rubi", locator := "9 Miscellaneous/9.3 Miscellaneous integration rules.m#65", revision := some "f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4", license := some "MIT"}]}

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #2** with `d f (m + 1) ≠ 0` and `m + r (q + 1) + 1 = 0`, over ℝ: integration by parts. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel0 : env "m" + env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hr : env "r" = (r : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hrel : (k : ℝ) + (r : ℝ) * ((l : ℝ) + 1) + 1 = 0 := by rw [← hm, ← hr, ← hq]; exact hrel0
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      ((k < 0 → ¬env "f" = 0 ∧ ¬w = 0) ∧ (r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simpa [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn] using h
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkr, e2]
    first | exact ⟨h1, h2, fun h => h3 (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1]
    first
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩, h4, h5⟩, hW1', hW2'⟩
      | exact ⟨⟨⟨⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩, h4, h5⟩, hW1'⟩, hW2'⟩
      | (trace_state; sorry)
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hk0, hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkr, e2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn]
    set u1 := (env "d" * env "f" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "d" * (env "m" + 1))⁻¹ with hu2_def
    have hU1 : env "d" * env "f" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "d" * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u1 + -1 * env "b" * env "n" * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℝ) * t ^ (r - 1) * t = (r : ℝ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "f"))
    have hin : HasDerivAt (fun w => (env "d" + env "e" * w ^ r)) (env "e" * ((r : ℝ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine ((((hFd.mul hDd).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ hz0, Toolkit.zpow_add_one_of _ _ hDz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hq, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V) * ((env "a" + env "b" * Lg + (env "d" + env "e" * Tr) * env "b" * (j : ℝ) * u2) * hU1 -
      ((env "d" + env "e" * Tr) * env "b" * (j : ℝ) * env "f" * u1) * hU2 +
      ((env "a" + env "b" * Lg) * env "f" * u1 * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * env "f" * u1 * ((l : ℝ) + 1) * env "e") * key +
      ((env "d" + env "e" * Tr) * env "b" * env "f" * u1) * htX)

end

section
open OSR OSR.Calculus

/-- integration.rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals from rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.5 #3** with `d f (m + 1) ≠ 0` and `m + r (q + 1) + 1 = 0`, over ℝ: integration by parts. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body
    rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : env "d" * env "f" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : env "d" * (env "m" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel0 : env "m" + env "r" * (env "q" + 1) + 1 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.var "r") (.app2 .add (.var "q") (.int 1)))) (.int 1)) (.int 0)) (by simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkr : intValue? (env "r") with _ | r
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hr : env "r" = (r : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hrel : (k : ℝ) + (r : ℝ) * ((l : ℝ) + 1) + 1 = 0 := by rw [← hm, ← hr, ← hq]; exact hrel0
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body →
      ((k < 0 → ¬env "f" = 0 ∧ ¬w = 0) ∧ (r < 0 → ¬w = 0) ∧ (l < 0 → ¬env "d" + env "e" * w ^ r = 0)) ∧
        (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simpa [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn] using h
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkr, e2]
    first | exact ⟨h1, h2, fun h => h3 (by omega)⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hD w hw
    simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1]
    first
      | exact ⟨⟨⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩, h4, h5⟩, hW1', hW2'⟩
      | exact ⟨⟨⟨⟨fun h => h1 (by omega), h2, fun h => h3 (by omega)⟩, h4, h5⟩, hW1'⟩, hW2'⟩
      | (trace_state; sorry)
  · simp only [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨⟨hk0, hr0, hl0⟩, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ (l + 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, hkr, e2]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ r) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkr, hkn]
    set u1 := (env "d" * env "f" * (env "m" + 1))⁻¹ with hu1_def
    set u2 := (env "d" * (env "m" + 1))⁻¹ with hu2_def
    have hU1 : env "d" * env "f" * (env "m" + 1) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : env "d" * (env "m" + 1) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.result) =
        fun w => (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ r) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u1 + -1 * env "b" * env "n" * u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkr, hkn, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hz : (env "f" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hz0 : (env "f" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (mul_ne_zero (hk0 h).1 (hk0 h).2)
      · exact Or.inr (by omega)
    have hx : t ≠ 0 ∨ 0 ≤ r := by
      by_cases h : r < 0
      · exact Or.inl (hr0 h)
      · exact Or.inr (by omega)
    have hDz : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l + 1 := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have hDz0 : (env "d" + env "e" * t ^ r) ≠ 0 ∨ 0 ≤ l := by
      by_cases h : l < 0
      · exact Or.inl (hl0 h)
      · exact Or.inr (by omega)
    have key : (r : ℝ) * t ^ (r - 1) * t = (r : ℝ) * t ^ r := by
      rcases em (r = 0) with h0 | h0
      · subst h0; simp
      · have h' : t ≠ 0 ∨ 0 ≤ r - 1 := by
          by_cases h : r < 0
          · exact Or.inl (hr0 h)
          · exact Or.inr (by omega)
        rw [show t ^ r = t ^ (r - 1) * t by rw [← Toolkit.zpow_add_one_of _ _ h', sub_add_cancel]]
        ring
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hz) ((hasDerivAt_id' t).const_mul (env "f"))
    have hin : HasDerivAt (fun w => (env "d" + env "e" * w ^ r)) (env "e" * ((r : ℝ) * t ^ (r - 1))) t :=
      ((hasDerivAt_zpow r t hx).const_mul (env "e")).const_add (env "d")
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ hDz) hin
    refine ((((hFd.mul hDd).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ hz0, Toolkit.zpow_add_one_of _ _ hDz0]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ r) ^ l = V
    generalize t ^ (r - 1) = R at key ⊢
    generalize t ^ r = Tr at key ⊢
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [hm, hq, hn] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V) * ((env "a" + env "b" * Lg + (env "d" + env "e" * Tr) * env "b" * (j : ℝ) * u2) * hU1 -
      ((env "d" + env "e" * Tr) * env "b" * (j : ℝ) * env "f" * u1) * hU2 +
      ((env "a" + env "b" * Lg) * env "f" * u1 * env "e" * Tr) * hrel +
      ((env "a" + env "b" * Lg) * env "f" * u1 * ((l : ℝ) + 1) * env "e") * key +
      ((env "d" + env "e" * Tr) * env "b" * env "f" * u1) * htX)

end

section
open OSR OSR.Calculus

/-- integration.rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.result rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.integrals from rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion with NeQ[d, 0] (numerically checked) -/
def rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "q"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .ne (.var "d") (.int 0)]
  priority := 9001
  description := "rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion with NeQ[d, 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:17" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#17"

/-- rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05 with NeQ[d, 0] (numerically checked) -/
def rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.int (-1)) (.var "q"),
    .int (.app2 .mul (.int 2) (.var "q")),
    .ne (.var "d") (.int 0)]
  priority := 9002
  description := "rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05 with NeQ[d, 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:16" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#16"

/-- rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[Multiply[2, d, f, Add[q, 1]], 0]; NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.app2 .mul (.var "b") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9018
  description := "rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReduction with NeQ[Multiply[2, d, f, Add[q, 1]], 0]; NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:13" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#13"

/-- rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[e, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.var "b") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9029
  description := "rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopy with NeQ[Multiply[e, Add[q, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:12" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#12"

/-- rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion with NeQ[d, 0] (numerically checked) -/
def rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "r", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "r"),
    .gt (.var "r") (.int 0),
    .int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .ne (.var "d") (.int 0)]
  priority := 9041
  description := "rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion with NeQ[d, 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:9" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#9"

/-- rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8 with NeQ[Multiply[e, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.var "m")) (.app2 .mul (.var "b") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.var "m")) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9042
  description := "rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8 with NeQ[Multiply[e, Add[q, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:8" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#8"

/-- rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05 with NeQ[Multiply[2, d, f, Add[q, 1]], 0]; NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked) -/
def rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.var "a") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.app2 .mul (.var "b") (.var "n"))) (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 3))) (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q"]
  conditions := [.int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9058
  description := "rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05 with NeQ[Multiply[2, d, f, Add[q, 1]], 0]; NeQ[Multiply[2, d, Add[q, 1]], 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:9" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#9"

/-- rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion with NeQ[d, 0] (numerically checked) -/
def rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "d") (.int 0)]
  priority := 9104
  description := "rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion with NeQ[d, 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:18" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#18"

/-- rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05 with NeQ[d, 0] (numerically checked) -/
def rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "d") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.var "x") (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "r", "p", "q"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .int (.var "q"),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "d") (.int 0)]
  priority := 9105
  description := "rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05 with NeQ[d, 0] (numerically checked)"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.5 u (a+b log(c x^n))^p:17" "3 Logarithms/3.1.5 u (a+b log(c x^n))^p.m#17"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction with NeQ[Multiply[d, f, Add[q, 1]], 0]; NeQ[Multiply[d, Add[q, 1]], 0] -/
def rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "q", "p"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0), .int (.var "p"), .gt (.var "p") (.int 0), .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int 0)]
  priority := 9241
  description := "rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction with NeQ[Multiply[d, f, Add[q, 1]], 0]; NeQ[Multiply[d, Add[q, 1]], 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:10" "3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p.m#10"

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hmq := hc (.eq (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2)) (.int 0)) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hmq
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .mul (.var "d") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA1
  rcases hk_m : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, -Real.log_eq_zero] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_m, hk_q, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_hkp := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  have hkp : 0 < kp := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkp; simp only [h_p] at g_hkp
    exact ord _ _ (by push_cast; simpa using g_hkp)
  have g_hkq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate])
  have hkq : kq < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkq; simp only [h_q] at g_hkq
    exact ord _ _ (by push_cast; simpa using g_hkq)
  have hk : k = -kq - 2 := by
    have : (k : ℝ) = ((-kq - 2 : ℤ) : ℝ) := by push_cast; rw [← h_m, ← h_q]; linear_combination hmq
    exact_mod_cast this
  have eq1 : intValue? (env "q" + 1) = some (kq + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have em1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1 * 1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have ep1' : intValue? (env "p" + -1) = some (kp - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k + 1 < 0 := by omega
  have hkp0 : ¬ kp < 0 := by omega
  have hkp1 : ¬ kp - 1 < 0 := by omega
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body →
      (env "d" + env "e" * w) ≠ 0 ∧ (i < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ i := by
    intro w h
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk0, hkp0] at h
    first | exact ⟨h.1 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1.1 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1.2 (by omega), h.2.1, h.2.2⟩ | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk0, hkp1, h1]
    first | exact ⟨h2', h3⟩ | done | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2', h3⟩ := hBody w hw
    simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hk1, hkp0, h1, hA0, hA1]
    first | exact ⟨h2', h3⟩ | done | (trace_state; sorry)
  · simp only [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hD0, -, hpos⟩ := hBody t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t) ^ (kq + 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t) ^ kq * (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp := by
      simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero]
    set W1 := (env "d" * env "f" * (env "q" + 1))⁻¹ with hW1_def
    have hW2e : (env "d" * (env "q" + 1))⁻¹ = env "f" * W1 := by
      rw [hW1_def]; casesm* _ ∧ _; field_simp
    have hU : env "d" * env "f" * (env "q" + 1) * W1 = 1 := by
      rw [hW1_def]; exact mul_inv_cancel₀ (by simp only [ne_eq, mul_eq_zero, not_or]; tauto)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => -1 * (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w) ^ (kq + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ i)) ^ kp * W1 + env "b" * env "n" * env "p" * (env "f" * W1) * Φ "I1" w := by
      funext w
      rw [← hW2e]
      simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_m, hk_q, hk_p, hk_n, eq1, ep1, ep1', em1, hm1, h2, -Real.log_eq_zero, hW1_def, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "f"))
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hDp := HasDerivAt.comp t (hasDerivAt_zpow (kq + 1) _ (Or.inl hD0)) hDd
    have hL := Toolkit.hasDerivAt_log_monomial (env "c") t i hpos
    have hZ := Toolkit.mul_intCast_div_self_of_monomial_pos (env "c") t i hpos
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    have hΛp := HasDerivAt.comp t (hasDerivAt_zpow kp _ (Or.inr (by omega))) hΛ
    refine (((((hEp.const_mul (-1)).mul hDp).mul hΛp).mul_const W1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of (env "f" * t) k (Or.inr (by omega)), zpow_add_one₀ hD0 kq,
      show (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ kp = (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1) * (env "a" + env "b" * Real.log (env "c" * t ^ i)) by rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "f" * t) ^ k = Ek
    generalize (env "d" + env "e" * t) ^ kq = Dq
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) ^ (kp - 1) = Lp
    generalize (env "a" + env "b" * Real.log (env "c" * t ^ i)) = L
    generalize (i : ℝ) / t = Z at hZ ⊢
    clear_value W1
    simp only [h_m, h_q, h_p, h_n] at hU ⊢
    rw [hk]
    push_cast
    linear_combination (-Dq * Ek * Lp * W1 * env "b" * env "d" * env "f" * (kp : ℝ) - Dq * Ek * Lp * W1 * env "b" * env "e" * env "f" * (kp : ℝ) * t) * hZ + (Dq * Ek * L * Lp) * hU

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.conditions rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.body rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.result rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.integrals := by
  intro env hc t hF
  have hmq := (hc (.eq (.var "m") (.var "q")) (by simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting])).2.2
  simp [eval] at hmq
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, eval, hkq] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, eval, hkp] at h
  have key : ∀ w : 𝕜, w ≠ 0 → w ^ kq * (env "d" + env "e" * w⁻¹) ^ kq = (env "e" + env "d" * w) ^ kq :=
    fun w hw => by rw [← mul_zpow]; congr 1; field_simp; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp] at hw ⊢
    have hw0 : w ≠ 0 := by tauto
    refine ⟨fun hk h0 => ?_, by tauto⟩
    have h1 : env "d" + env "e" * w⁻¹ = 0 := by
      rw [show env "d" + env "e" * w⁻¹ = (env "e" + env "d" * w) * w⁻¹ by field_simp; ring,
        h0, zero_mul]
    tauto
  · exact Eventually.of_forall fun _ => by simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, assignmentWithIntegralValues]
  · simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.integrals.map (·.1)) Φ "x" w)
        rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht0 : t ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I] at h
      tauto
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp]
    exact Or.inl (key t ht0).symm

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_real_integer_exponents : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.Holds .real := rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_complex_integer_exponents : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting.Holds .complex := rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.conditions rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.body rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.result rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.integrals := by
  intro env hc t hF
  have hmq := (hc (.eq (.var "m") (.var "q")) (by simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU])).2.2
  simp [eval] at hmq
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, eval, hkq] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, eval, hkp] at h
  have key : ∀ w : 𝕜, w ≠ 0 → w ^ kq * (env "d" + env "e" * w⁻¹) ^ kq = (env "e" + env "d" * w) ^ kq :=
    fun w hw => by rw [← mul_zpow]; congr 1; field_simp; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp] at hw ⊢
    have hw0 : w ≠ 0 := by tauto
    refine ⟨fun hk h0 => ?_, by tauto⟩
    have h1 : env "d" + env "e" * w⁻¹ = 0 := by
      rw [show env "d" + env "e" * w⁻¹ = (env "e" + env "d" * w) * w⁻¹ by field_simp; ring,
        h0, zero_mul]
    tauto
  · exact Eventually.of_forall fun _ => by simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, assignmentWithIntegralValues]
  · simp only [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.integrals.map (·.1)) Φ "x" w)
        rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.result) = Φ "I1" := by
      funext w; simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht0 : t ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, Defined, eval, Toolkit.toInt_neg_one I] at h
      tauto
    simp [rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp]
    exact Or.inl (key t ht0).symm

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_real_integer_exponents : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.Holds .real := rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_complex_integer_exponents : rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU.Holds .complex := rubi03_01_04Rule001XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerRewritingU_holds_of_laws_integer_exponents FieldInterpretation.complex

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #17** with `d ≠ 0`: `(d + e x)/x - e = d/x`.** -/
theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.conditions rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e1 : I.toInt? (env "q" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_q, hk_n, e1, Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "d" + (env "e" * t)) ^ (k + 1) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_q, hk_n, e1, Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t)) ^ k * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_q, hk_n, e1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body = (((env "d" + (env "e" * t)) ^ k * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹) := by
      simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, eval, hk_p, hk_q, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (fun h' => by simp_all)
      · exact Or.inr (by omega)
    rw [Toolkit.zpow_add_one_of _ _ hD0]
    have hx : t * t⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "d" + (env "e" * t)) ^ k = Y
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t⁻¹ = xi at hx ⊢
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Y * Lp * xi) * hd + (Y * Lp * env "e" * di) * hx

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.Holds .real :=
  rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.Holds .complex :=
  rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **3.1.5 #16** with `d ≠ 0`: `(d + e x)/x - e = d/x`.** -/
theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.conditions rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e1 : I.toInt? (env "q" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_q, hk_n, e1, Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "d" + (env "e" * t)) ^ (k + 1) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_q, hk_n, e1, Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((env "d" + (env "e" * t)) ^ k * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_q, hk_n, e1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body = (((env "d" + (env "e" * t)) ^ k * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹) := by
      simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, eval, hk_p, hk_q, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hD0 : (env "d" + (env "e" * t)) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (fun h' => by simp_all)
      · exact Or.inr (by omega)
    rw [Toolkit.zpow_add_one_of _ _ hD0]
    have hx : t * t⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "d" + (env "e" * t)) ^ k = Y
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t⁻¹ = xi at hx ⊢
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Y * Lp * xi) * hd + (Y * Lp * env "e" * di) * hx

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.Holds .real :=
  rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.Holds .complex :=
  rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **3.1.4 #9** with `d ≠ 0`: `1 - e xʳ/(d + e xʳ) = d/(d + e xʳ)`.** -/
theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.conditions rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.body rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.result rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  rcases hk_m : I.toInt? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r, hk_m] at h
  have h_m : env "m" = (mm : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r, hk_m, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e1 : I.toInt? (env "m" + env "r") = some (mm + l) := (I.toInt?_eq _ _).2 (by rw [h_m, h_r]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r, hk_m, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, hk_p, hk_r, hk_m, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_r, hk_m, hk_n, e1, Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((t ^ mm * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_r, hk_m, hk_n, e1, Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((t ^ (mm + l) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (env "d" + (env "e" * t ^ l))⁻¹)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_r, hk_m, hk_n, e1, Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.body = ((t ^ mm * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (env "d" + (env "e" * t ^ l))⁻¹) := by
      simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, eval, hk_p, hk_r, hk_m, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have hz : t ≠ 0 ∨ mm + l ≠ 0 ∨ mm = 0 ∧ l = 0 := by
      by_cases ht0 : t = 0
      · right
        have hm : 0 ≤ mm := by by_contra hm; simp_all
        have hl : 0 ≤ l := by by_contra hl; simp_all
        omega
      · exact Or.inl ht0
    rw [zpow_add' hz]
    have hA : (env "d" + (env "e" * t ^ l)) * (env "d" + (env "e" * t ^ l))⁻¹ = 1 := mul_inv_cancel₀ (by simp_all)
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "d" + (env "e" * t ^ l))⁻¹ = Ai at hA ⊢
    generalize t ^ mm = X
    generalize t ^ l = Xr at hA ⊢
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (-(X * Lp * di)) * hA + (X * Lp * Ai) * hd

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.Holds .real :=
  rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.Holds .complex :=
  rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **3.1.4 #18** with `d ≠ 0`: `(d + e xʳ)/x - e xʳ⁻¹ = d/x`.** -/
theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.conditions rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e1 : I.toInt? (env "q" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e2 : I.toInt? (env "r" + -1 * 1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have e2' : I.toInt? (env "r" + -1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "d" + (env "e" * t ^ l)) ^ (k + 1) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((t ^ (l + ((-1) * 1)) * (env "d" + (env "e" * t ^ l)) ^ k) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body = (((env "d" + (env "e" * t ^ l)) ^ k * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹) := by
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have ht0 : t ≠ 0 := by simp_all
    have hD0 : (env "d" + (env "e" * t ^ l)) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (fun h' => by simp_all)
      · exact Or.inr (by omega)
    rw [Toolkit.zpow_add_one_of _ _ hD0, show l + -1 * 1 = l - 1 by ring, zpow_sub_one₀ ht0]
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "d" + (env "e" * t ^ l)) ^ k = Y
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t ^ l = Xr
    generalize t⁻¹ = xi
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Y * Lp * xi) * hd

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.Holds .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.Holds .complex :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- **3.1.5 #17** with `d ≠ 0`: `(d + e xʳ)/x - e xʳ⁻¹ = d/x`.** -/
theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.conditions rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals := by
  intro env hc t hF
  have hd0 : env "d" ≠ 0 := by
    have h := hc (.ne (.var "d") (.int 0)) (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hk_p : I.toInt? (env "p") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p] at h
  have h_p : env "p" = (i : 𝕜) := (I.toInt?_eq _ _).1 hk_p
  rcases hk_q : I.toInt? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q] at h
  have h_q : env "q" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_q
  rcases hk_r : I.toInt? (env "r") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_r] at h
  have h_r : env "r" = (l : 𝕜) := (I.toInt?_eq _ _).1 hk_r
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n] at h
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have e1 : I.toInt? (env "q" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_q]; push_cast; ring)
  have e2 : I.toInt? (env "r" + -1 * 1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have e2' : I.toInt? (env "r" + -1) = some (l + -1 * 1) := (I.toInt?_eq _ _).2 (by rw [h_r]; push_cast; ring)
  have h0 := hF.self_of_nhds
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one] at h0
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    all_goals
      filter_upwards [hF] with w hw
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one] at hw
      simp [Defined, eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
      first
        | done
        | exact hw.1
        | exact ⟨⟨fun h => hw.1.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨hw.1, hw.2.1⟩
        | exact ⟨hw.1, hw.2.2⟩
        | exact ⟨⟨fun h => by
            by_cases hm : mm < 0
            · exact hw.1.1 hm
            · exact hw.2.1 (by omega), hw.1.2⟩, hw.2⟩
        | exact ⟨⟨⟨hw.1.1.1, fun h => hw.1.1.2 (by omega)⟩, hw.1.2⟩, hw.2⟩
        | exact ⟨⟨fun _ => hw.2, hw.1.1.1, hw.1.1.2⟩, hw.1.2⟩
  · exact Eventually.of_forall fun w => by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd0]
  · simp only [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((((env "d" + (env "e" * t ^ l)) ^ (k + 1) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹)) t := by
      convert hΦ1 using 1
      simp [eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
    have hΦ2' : HasDerivAt (Φ "I2") (((t ^ (l + ((-1) * 1)) * (env "d" + (env "e" * t ^ l)) ^ k) * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i)) t := by
      convert hΦ2 using 1
      simp [eval, hk_p, hk_q, hk_r, hk_n, e1, e2, e2', Toolkit.toInt_neg_one]
    have hEF : eval I (Function.update env "x" t) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body = (((env "d" + (env "e" * t ^ l)) ^ k * (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i) * (t)⁻¹) := by
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, eval, hk_p, hk_q, hk_r, hk_n, Toolkit.toInt_neg_one]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result) =
        fun w => (((1 * (env "d")⁻¹) * Φ "I1" w) + ((((-1) * env "e") * (env "d")⁻¹) * Φ "I2" w)) := by
      funext w
      simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
      try first | ring1 | simp
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have ht0 : t ≠ 0 := by simp_all
    have hD0 : (env "d" + (env "e" * t ^ l)) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (fun h' => by simp_all)
      · exact Or.inr (by omega)
    rw [Toolkit.zpow_add_one_of _ _ hD0, show l + -1 * 1 = l - 1 by ring, zpow_sub_one₀ ht0]
    have hd : env "d" * (env "d")⁻¹ = 1 := mul_inv_cancel₀ hd0
    generalize (env "d" + (env "e" * t ^ l)) ^ k = Y
    generalize (env "a" + (env "b" * I.ln (env "c" * t ^ j))) ^ i = Lp
    generalize t ^ l = Xr
    generalize t⁻¹ = xi
    generalize (env "d")⁻¹ = di at hd ⊢
    linear_combination (Y * Lp * xi) * hd

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.Holds .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_complex_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.Holds .complex :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #12** with `e (q + 1) ≠ 0`, `m > 0` and `q < -1`, over ℝ: integration by parts, from `x (n/x) = n`. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgm := hc (.gt (.var "m") (.int 0)) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgm
    rw [hm] at hgm; exact_mod_cast hgm
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [hq] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e1' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body →
      (env "d" + env "e" * w) ≠ 0 ∧ (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
    first | exact ⟨h.1.2 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1.2 (by omega), h.2⟩ | (trace_state; sorry)
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, e1, e1', e2]
    first
      | exact ⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩, hW'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, e2, hm1]
    first
      | exact ⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩, hW'⟩
  · simp only [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hD0, -, hc0⟩ := ht
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 1) * (env "d" + env "e" * t) ^ (l + 1) * (env "a" * env "m" + env "b" * env "n" + env "b" * env "m" * Real.log (env "c" * t ^ j))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', e2]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkn]
    set u := (env "e" * (env "q" + 1))⁻¹ with hu_def
    have hU : env "e" * (env "q" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" * w) ^ k * (env "d" + env "e" * w) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u + -1 * env "f" * u * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, e2, hm1, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ k) ((k : ℝ) * (env "f" * t) ^ (k - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr hk.le)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hD0)) hlin
    refine ((((hFd.mul hDd).mul hd1).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    have hFk : (env "f" * t) ^ k = (env "f" * t) ^ (k - 1) * (env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hFk, Toolkit.zpow_add_one_of _ _ (Or.inl hD0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ (k - 1) = Z
    generalize (env "d" + env "e" * t) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [hm, hq, hn] at hU ⊢
    push_cast
    linear_combination (Z * env "f" * t * V * (env "a" + env "b" * Lg)) * hU + (Z * env "f" * V * (env "d" + env "e" * t) * env "b" * u) * htX

/-- **3.1.5 #8** with `e (q + 1) ≠ 0`, `m > 0` and `q < -1`, over ℝ: integration by parts, from `x (n/x) = n`. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.conditions rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.body
    rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.result rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "e" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "e") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgm := hc (.gt (.var "m") (.int 0)) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate])
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
  have hm : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hn : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgm
    rw [hm] at hgm; exact_mod_cast hgm
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [hq] at hgq; exact_mod_cast hgq
  have e1 : intValue? (env "m" + -1 * 1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e1' : intValue? (env "m" + -1) = some (k - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.body →
      (env "d" + env "e" * w) ≠ 0 ∧ (j < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
    first | exact ⟨h.1.2 (by omega), h.2.1, h.2.2⟩ | exact ⟨h.1.2 (by omega), h.2⟩ | (trace_state; sorry)
  have ht := hD t hF.self_of_nhds
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkn, e1, e1', e2]
    first
      | exact ⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩, hW'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, e2, hm1]
    first
      | exact ⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩
      | exact ⟨⟨⟨fun h => absurd h (by omega), fun _ => h1⟩, h2, h3⟩, hW'⟩
  · simp only [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hD0, -, hc0⟩ := ht
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (k - 1) * (env "d" + env "e" * t) ^ (l + 1) * (env "a" * env "m" + env "b" * env "n" + env "b" * env "m" * Real.log (env "c" * t ^ j))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e1, e1', e2]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkn]
    set u := (env "e" * (env "q" + 1))⁻¹ with hu_def
    have hU : env "e" * (env "q" + 1) * u = 1 := by rw [hu_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.result) =
        fun w => (env "f" * w) ^ k * (env "d" + env "e" * w) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u + -1 * env "f" * u * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkm, hkn, e2, hm1, hu_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ k) ((k : ℝ) * (env "f" * t) ^ (k - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow k _ (Or.inr hk.le)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hlin : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      have := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | ring1 | rfl | (funext w; simp only [id])
    have hDd := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hD0)) hlin
    refine ((((hFd.mul hDd).mul hd1).mul_const u).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    have hFk : (env "f" * t) ^ k = (env "f" * t) ^ (k - 1) * (env "f" * t) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hFk, Toolkit.zpow_add_one_of _ _ (Or.inl hD0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ (k - 1) = Z
    generalize (env "d" + env "e" * t) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u
    simp only [hm, hq, hn] at hU ⊢
    push_cast
    linear_combination (Z * env "f" * t * V * (env "a" + env "b" * Lg)) * hU + (Z * env "f" * V * (env "d" + env "e" * t) * env "b" * u) * htX

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.4 #13** with `2 d f (q + 1) ≠ 0`, `m < 0` and `q < -1`, over ℝ: integration by parts. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real_integer_exponents : rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (2 * env "d" * env "f" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (2 * env "d" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
  have hgm := hc (.gt (.int 0) (.var "m")) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have hk : k < 0 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgm
    rw [h_m] at hgm; exact_mod_cast hgm
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body →
      ¬env "f" = 0 ∧ ¬w = 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 ∧ (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn, h2] at h
    first | exact ⟨(h.1.1 hk).1, (h.1.1 hk).2, h.1.2 (by omega), h.2.1, h.2.2⟩ | (trace_state; sorry)
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hf, hw0, h1, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, e2, h2]
    first | exact ⟨⟨fun _ => ⟨hf, hw0⟩, fun _ => h1⟩, h3, h4⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨hf, hw0, h1, h3, h4⟩ := hD w hw
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkn, h2, hm1]
    exact ⟨⟨⟨⟨fun _ => ⟨hf, hw0⟩, fun _ => h1⟩, h3, h4⟩, by simpa using hW1'⟩, by simpa using hW2'⟩
  · simp only [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hf0, ht0, hQ0, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ 2) ^ (l + 1) * (env "a" * (env "m" + 2 * env "q" + 3) + env "b" * env "n" + env "b" * (env "m" + 2 * env "q" + 3) * Real.log (env "c" * t ^ j))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, e2, hkn, h2]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ 2) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkn, h2]
    set u1 := (2 * env "d" * env "f" * (env "q" + 1))⁻¹ with hu1_def
    set u2 := (2 * env "d" * (env "q" + 1))⁻¹ with hu2_def
    have hU1 : (2 * env "d" * env "f" * (env "q" + 1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (2 * env "d" * (env "q" + 1)) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result) =
        fun w => -1 * (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ 2) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkn, h2, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hF0 : (env "f" * t) ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; ring1)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hF0)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hQ0)) hQd
    refine (((((hFd.const_mul (-1)).mul hQp).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hF0), Toolkit.zpow_add_one_of _ _ (Or.inl hQ0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ 2) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [h_m, h_q, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V * (env "a" + env "b" * Lg) + (P * V * (env "a" + env "b" * Lg) * (((k : ℝ) + 1) * (env "d" + env "e" * t ^ 2) + 2 * ((l : ℝ) + 1) * env "e" * t ^ 2) + P * V * (env "d" + env "e" * t ^ 2) * env "b" * (j : ℝ)) * env "f" * u1) * hU2 -
      ((P * V * (env "a" + env "b" * Lg) * (((k : ℝ) + 1) * (env "d" + env "e" * t ^ 2) + 2 * ((l : ℝ) + 1) * env "e" * t ^ 2) + P * V * (env "d" + env "e" * t ^ 2) * env "b" * (j : ℝ)) * u2) * hU1 -
      (P * V * (env "d" + env "e" * t ^ 2) * env "b" * u1 * env "f") * htX

/-- **3.1.5 #9** with `2 d f (q + 1) ≠ 0`, `m < 0` and `q < -1`, over ℝ: integration by parts. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_real_integer_exponents : rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.conditions rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.body
    rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.result rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW1 : (2 * env "d" * env "f" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "f")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW2 : (2 * env "d" * (env "q" + 1)) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hgq := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate])
  have hgm := hc (.gt (.int 0) (.var "m")) (by simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  rcases hkq : intValue? (env "q") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  have h_q : env "q" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  rcases hkn : intValue? (env "n") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn] at h
  have h_n : env "n" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hl : l < -1 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
    rw [h_q] at hgq; exact_mod_cast hgq
  have hk : k < 0 := by
    simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgm
    rw [h_m] at hgm; exact_mod_cast hgm
  have e1 : intValue? (env "m" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have e2 : intValue? (env "q" + 1) = some (l + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.body →
      ¬env "f" = 0 ∧ ¬w = 0 ∧ (env "d" + env "e" * w ^ 2) ≠ 0 ∧ (j < 0 → ¬w = 0) ∧ 0 < env "c" * w ^ j := by
    intro w h
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, hkn, h2] at h
    first | exact ⟨(h.1.1 hk).1, (h.1.1 hk).2, h.1.2 (by omega), h.2.1, h.2.2⟩ | (trace_state; sorry)
  have hW1' := hW1
  have hW2' := hW2
  simp only [ne_eq, mul_eq_zero, not_or] at hW1' hW2'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hf, hw0, h1, h3, h4⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, hkn, e2, h2]
    first | exact ⟨⟨fun _ => ⟨hf, hw0⟩, fun _ => h1⟩, h3, h4⟩ | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    obtain ⟨hf, hw0, h1, h3, h4⟩ := hD w hw
    simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkn, h2, hm1]
    exact ⟨⟨⟨⟨fun _ => ⟨hf, hw0⟩, fun _ => h1⟩, h3, h4⟩, by simpa using hW1'⟩, by simpa using hW2'⟩
  · simp only [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hf0, ht0, hQ0, -, hc0⟩ := hD t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ k * (env "d" + env "e" * t ^ 2) ^ (l + 1) * (env "a" * (env "m" + 2 * env "q" + 3) + env "b" * env "n" + env "b" * (env "m" + 2 * env "q" + 3) * Real.log (env "c" * t ^ j))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, e2, hkn, h2]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.body = (env "f" * t) ^ k * (env "d" + env "e" * t ^ 2) ^ l * (env "a" + env "b" * Real.log (env "c" * t ^ j)) := by
      simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, hkn, h2]
    set u1 := (2 * env "d" * env "f" * (env "q" + 1))⁻¹ with hu1_def
    set u2 := (2 * env "d" * (env "q" + 1))⁻¹ with hu2_def
    have hU1 : (2 * env "d" * env "f" * (env "q" + 1)) * u1 = 1 := by rw [hu1_def]; exact mul_inv_cancel₀ hW1
    have hU2 : (2 * env "d" * (env "q" + 1)) * u2 = 1 := by rw [hu2_def]; exact mul_inv_cancel₀ hW2
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.result) =
        fun w => -1 * (env "f" * w) ^ (k + 1) * (env "d" + env "e" * w ^ 2) ^ (l + 1) * (env "a" + env "b" * Real.log (env "c" * w ^ j)) * u1 + u2 * Φ "I1" w := by
      funext w
      simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, e1, e2, hkn, h2, hm1, hu1_def, hu2_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hF0 : (env "f" * t) ≠ 0 := mul_ne_zero hf0 ht0
    have hQd : HasDerivAt (fun w => (env "d" + env "e" * w ^ 2)) (env "e" * (2 * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d")
      convert this using 1 <;> first | (norm_num; ring1) | ring1 | rfl | (funext w; ring1)
    have hd1 : HasDerivAt (fun w => (env "a" + env "b" * Real.log (env "c" * w ^ j))) (env "b" * ((j : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t j hc0).const_mul _).const_add _
    have hFd : HasDerivAt (fun w => (env "f" * w) ^ (k + 1)) (((k + 1 : ℤ) : ℝ) * (env "f" * t) ^ (k + 1 - 1) * (env "f" * 1)) t :=
      HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (Or.inl hF0)) ((hasDerivAt_id' t).const_mul (env "f"))
    have hQp := HasDerivAt.comp t (hasDerivAt_zpow (l + 1) _ (Or.inl hQ0)) hQd
    refine (((((hFd.const_mul (-1)).mul hQp).mul hd1).mul_const u1).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right, Pi.mul_apply]
    rw [Toolkit.zpow_add_one_of _ _ (Or.inl hF0), Toolkit.zpow_add_one_of _ _ (Or.inl hQ0)]
    have htX := mul_intCast_div_self_of_monomial_pos _ t j hc0
    generalize (env "f" * t) ^ k = P
    generalize (env "d" + env "e" * t ^ 2) ^ l = V
    generalize Real.log (env "c" * t ^ j) = Lg at htX ⊢
    generalize (j : ℝ) / t = X at htX ⊢
    clear_value u1 u2
    simp only [h_m, h_q, h_n] at hU1 hU2 ⊢
    push_cast
    linear_combination (P * V * (env "a" + env "b" * Lg) + (P * V * (env "a" + env "b" * Lg) * (((k : ℝ) + 1) * (env "d" + env "e" * t ^ 2) + 2 * ((l : ℝ) + 1) * env "e" * t ^ 2) + P * V * (env "d" + env "e" * t ^ 2) * env "b" * (j : ℝ)) * env "f" * u1) * hU2 -
      ((P * V * (env "a" + env "b" * Lg) * (((k : ℝ) + 1) * (env "d" + env "e" * t ^ 2) + 2 * ((l : ℝ) + 1) * env "e" * t ^ 2) + P * V * (env "d" + env "e" * t ^ 2) * env "b" * (j : ℝ)) * u2) * hU1 -
      (P * V * (env "d" + env "e" * t ^ 2) * env "b" * u1 * env "f") * htX

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.1.4 #17: splitting into two integrals. -/
theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.conditions
      rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result
      rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hl1, hi2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * t) (q + 1) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 3.1.4 #9: splitting into two integrals. -/
theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.conditions
      rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.body rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.result
      rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, ho2, hi3, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + r) :=
    (hba.and hbe).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + r) h h2
      (by push_cast; ring)).1
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbew := al.ne_zero _ _ hbe.self_of_nhds
  have hp1 : P.pow t (m + r) = P.pow t m * P.pow t r := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + r) hba.self_of_nhds hbe.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (m + r) = W2 at *
  generalize P.pow t m = W3 at *
  generalize P.pow t r = W4 at *
  generalize P.pow t n = W5 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hz6 : d + e * W4 = z6 at *
  field_simp
  subst hz4 hz6
  grind

theorem rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_real : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 3.1.4 #18: splitting into two integrals. -/
theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.conditions
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.result
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) (q + 1) = W2 at *
  generalize P.pow (d + e * P.pow t r) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : d + e * W5 = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz2 hz5
  grind

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.4 #12: lowering `m` by 1 and raising `q` by 1. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hd2.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.4 #2: raising `q` by 1. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5, hn6⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_real : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.4 #13: raising `q` by 1. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.4 #10: raising `q` by 1 and lowering `p` by 1. -/
theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.conditions
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.body rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.result
      rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, ho1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow x n)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hd1.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow v n)) hbe.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = P.pow (a + b * I.ln (c * P.pow t n))
    p / (a + b * I.ln (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W2 at *
  generalize P.pow (d + e * t) (q + 1) = W3 at *
  generalize P.pow (f * t) (m + 1) = W4 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W5 at *
  generalize P.pow (f * t) m = W6 at *
  generalize P.pow t n = W7 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz5
  grind

theorem rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_real : rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule015XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 3.1.4 #3: rewriting as another integral. -/
theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.conditions
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.body rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.result
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.integrals rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hi1, ho1, hio1, he2, hn1⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, r + (-1) = k) ∨ I.lt 0 f :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (0), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base f t (r + (-1)) hmi hba.self_of_nhds hd1.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hg1 : ¬r = 0 := by grind
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (P.pow t r)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t r), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t r)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbe.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (a + b * I.ln (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (lc.ln _ hbe.self_of_nhds)
      ((hasDerivAt_id' (P.pow t r)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v r) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t r)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t r) = ln1 at *
  generalize P.pow f (r + (-1)) = W3 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

/-- 3.1.4 #2: raising `q` by 1. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "Lp37LogConstant" = Lp37LogConstant, env "a" = a, env
    "b" = b, env "c" = c, env "d" = d, env "e" = e, env "env" = env, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨hn5, hn6⟩, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_real : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase.HoldsForAllExponents .real :=
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionListCopyNondegenerateConstantLogCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

omit [CharZero 𝕜] in
/-- 3.1.5 #16: splitting into two integrals. -/
theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.conditions
      rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result
      rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hl1, hi2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 h2 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * t) (q + 1) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow t n = W4 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp
  subst hz1 hz4
  grind

theorem rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_real : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 3.1.5 #17: splitting into two integrals. -/
theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.conditions
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.result
      rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩, hbf⟩ := hF
  obtain ⟨hi1, ho1, hi2, hl1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow t n)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) (q + 1) = W2 at *
  generalize P.pow (d + e * P.pow t r) q = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  generalize hz2 : d + e * W5 = z2 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp
  subst hz2 hz5
  grind

theorem rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.5 #8: lowering `m` by 1 and raising `q` by 1. -/
theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.conditions
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.body rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.result
      rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v)
    hd2.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t) (q + 1) = P.pow (d + e * t) q * (d + e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (d + e * t) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_real : rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule018XPowerTimesLinearPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule8Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 3.1.5 #3: raising `q` by 1. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5, hn6⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_real : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.1.5 #9: raising `q` by 1. -/
theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.conditions
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.result
      rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4, hn5⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbd.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbc.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_real : rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule019XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 3.1.5 #4: rewriting as another integral. -/
theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.conditions
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.body rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.result
      rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.integrals rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hi1, ho1, hio1, he2, hn1⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (r + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hmi : (∃ k : ℤ, r + (-1) = k) ∨ I.lt 0 f :=
    hio1.imp (fun ⟨k, hk⟩ => ⟨k + (0), by
      have hk := (I.toInt?_eq _ _).1 hk
      push_cast
      linear_combination hk⟩) id
  obtain ⟨hme, hmp⟩ := al.mul_base f t (r + (-1)) hmi hba.self_of_nhds hd1.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hg1 : ¬r = 0 := by grind
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (d + e * x) q :=
    (((hasDerivAt_id' (P.pow t r)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t r), I.lnDefined (c * x) :=
    ((hasDerivAt_id' (P.pow t r)).const_mul _).continuousAt.eventually
      (lc.nhds _ hbe.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t r), P.powDefined (a + b * I.ln (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (lc.ln _ hbe.self_of_nhds)
      ((hasDerivAt_id' (P.pow t r)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbf.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v r) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hbb.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  simp only [hmp]
  have hp1 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hu1 hu2 hu3 hba hbb hbc hbd hbe hbf hd1 h1 hp1
  generalize P.pow (a + b * I.ln (c * P.pow t r)) p = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize I.ln (c * P.pow t r) = ln1 at *
  generalize P.pow f (r + (-1)) = W3 at *
  generalize P.pow t (r + (-1)) = W4 at *
  generalize P.pow t r = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * ln1 = z6 at *
  field_simp

theorem rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate_holds_real : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate.HoldsForAllExponents .real :=
  rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

/-- 3.1.5 #3: raising `q` by 1. -/
theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.conditions
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.body rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.result
      rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.integrals := by
  intro env hcs t hF
  simp [rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase, rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "ConditionHoldsWithPowers" = ConditionHoldsWithPowers, env "Lp37LogConstant" = Lp37LogConstant, env "a" = a, env
    "b" = b, env "c" = c, env "d" = d, env "e" = e, env "env" = env, env "f" = f, env "m" = m, env
    "n" = n, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, ⟨hn5, hn6⟩, -⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v r)
    hd1.self_of_nhds (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (lc.ln _ hbe.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbd.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _)).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * P.pow t r) (q + 1) = P.pow (d + e * P.pow t r) q * (d + e * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hd1 hd2 h1 hp1 hp2
  generalize P.pow (d + e * P.pow t r) (q + 1) = W1 at *
  generalize P.pow (d + e * P.pow t r) q = W2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize I.ln (c * P.pow t n) = ln1 at *
  generalize P.pow (f * t) m = W4 at *
  generalize P.pow t r = W5 at *
  generalize P.pow t n = W6 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_real : rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase.HoldsForAllExponents .real :=
  rubi03_01_04Rule004XPowerTimesBinomialPowerTimesLinearInLogOfXPowerReductionCopyFrom03_01_05Rule3NondegenerateConstantLogCase_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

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

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.x rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.conditions rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.body rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.result
      rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.integrals rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 12) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    2) rfl)) hn) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K A hv (hc _
    (List.mem_of_getElem? (i := 1) rfl)) hn))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)))) (.var rfl) (by decide))

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution .real :=
  rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution .complex :=
  rubi03_01_04Rule028XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.body rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.result rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨k1, hi1⟩, Ho1, ⟨k2, rfl⟩, Hg1, Ho2, Hg2, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : m = -q + (k1 : 𝕜) - 2 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := f * x) (e := -q + (k1 : 𝕜) - 2 + 1) (r := P.pow (f
      * x) (-q + (k1 : 𝕜) - 2) * (f * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := d + e * x) (e := q + 1) (r := P.pow (d + e * x) q * (d + e
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := -q + (k1 : 𝕜) - 2 + 1 + -1) (r := P.pow (f
      * x) (-q + (k1 : 𝕜) - 2)) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := d + e * x) (e := q + 1 + -1) (r := P.pow (d + e * x) q) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2]
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k2 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k2) k2 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k2 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k2
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k2) (L.pow.ne_zero _ _ H11) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k2 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k2 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k2 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k2 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k2 - 1) ((L.pow.ne_zero _ _ H11))
      (by push_cast; ring) (hz1)
  simp only [hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Hg2
      (by push_cast; linear_combination -h)
  have hn2 : d * f * (q + 1) ≠ 0 := by
    rw [show d * f * (q + 1) = d * f * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H1)) (hn1)
  have hn3 : d * (q + 1) ≠ 0 := by
    rw [show d * (q + 1) = d * (q + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨⟨⟨H7, hp2.1⟩, ⟨H9, H10⟩, hp6.1⟩, ⟨H7, hp2.1⟩, ⟨H9, H10⟩, hp8.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, hp2.1⟩,
      ⟨H9, H10⟩, hp6.1⟩, hn2⟩, hn3⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.ln lc H10 rfl⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H9)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn4 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (d + e * x) q = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (-q + (k1 : 𝕜) - 2) = X3 at *
  generalize I.ln (c * X2) = X4 at *
  generalize (a + b * I.ln (c * X2)) ^ k2 = X5 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (NatCombinationOfPositiveDifferencesNonzeroLaw.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule017XPowerTimesLinearPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.conditions rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.body rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.result rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 H3 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (rfl)
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H17) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * r * (q + 1) ≠ 0 := by
    rw [show e * r * (q + 1) = e * r * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, hp4.1⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * (a + b * I.ln (c
      * P.pow x n)) ^ k1)) ((L.alg.mul_base _ _ _ Ho1 H12 hp1.1).2.trans (by rw [hp1.2])) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.conditions
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.body rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.result
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 H3 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (rfl)
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H17) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * r * (q + 1) ≠ 0 := by
    rw [show e * r * (q + 1) = e * r * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, hp4.1⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * (a + b * I.ln (c
      * P.pow x n)) ^ k1)) ((L.alg.mul_base _ _ _ Ho1 H12 hp1.1).2.trans (by rw [hp1.2])) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05 .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E)
        (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.conditions rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.body
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.result rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 H3 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (rfl)
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H17) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * r * (q + 1) ≠ 0 := by
    rw [show e * r * (q + 1) = e * r * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, hp4.1⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * (a + b * I.ln (c
      * P.pow x n)) ^ k1)) ((L.alg.mul_base _ _ _ Ho1 H12 hp1.1).2.trans (by rw [hp1.2])) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P)
    (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.conditions
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.body rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.result
        rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "r" = r, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Hg1, Ho1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain ⟨⟨H12, H13, H14⟩, ⟨H15, H16⟩, H17⟩ := hF
  have hp1 := L.shift (v := x) (e := r + -1 * 1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hsd1 := S.scale (f) (x) _ Ho1 H3 hp1.1
  have hsc1 := L.alg.mul_base _ _ _ Ho1 hsd1 hp1.1
  have hp2 := L.shift (v := x) (e := r + -1) (r := P.pow x r * x⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H15 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2, hp3.2]
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜)) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1) k1 (L.pow.ne_zero _ _ H17)
      (by ring) (rfl)
  have hp5 := L.shift (v := d + e * P.pow x r) (e := q + 1) (r := P.pow (d + e * P.pow x r) q
      * (d + e * P.pow x r)) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := d + e * P.pow x r) (e := q + 1 + -1) (r := P.pow (d + e
      * P.pow x r) q) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz1 : (a + b * I.ln (c * P.pow x n)) ^ (k1 - 1) = (a + b * I.ln (c * P.pow x n)) ^ k1
      * (a + b * I.ln (c * P.pow x n))⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H17) 1 (-1)
          (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.ln (c * P.pow x n)) (e := (k1 : 𝕜) + -1 * 1) (r := (a + b
      * I.ln (c * P.pow x n)) ^ k1 * (a + b * I.ln (c
      * P.pow x n))⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H17))
      (by push_cast; ring) (hz1)
  simp only [hp4.2, hp5.2, hp6.2, hp7.2, hp8.2]
  have hn1 : q + 1 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination h)
  have hn2 : e * r * (q + 1) ≠ 0 := by
    rw [show e * r * (q + 1) = e * r * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (H7)) (hn1)
  refine ⟨⟨⟨⟨H13, hp5.1⟩, ⟨H15, H16⟩, hp8.1⟩, (L.pow.ne_zero _ _ H13)⟩, ⟨⟨⟨⟨⟨hsc1.1, H13, hp5.1⟩,
      ⟨H15, H16⟩, hp4.1⟩, hn2⟩, hsc1.1, hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H16 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub (-(P.pow (d + e * P.pow x r) q * (a + b * I.ln (c
      * P.pow x n)) ^ k1)) ((L.alg.mul_base _ _ _ Ho1 H12 hp1.1).2.trans (by rw [hp1.2])) ?_
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H15)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : a + b * I.ln (c * P.pow x n) ≠ 0 := (L.pow.ne_zero _ _ H17)
  have hn3 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow x r = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (f * x) (r + -1 * 1) = X3 at *
  generalize P.pow f (r + -1 * 1) = X4 at *
  generalize I.ln (c * X2) = X5 at *
  generalize P.pow (d + e * X1) q = X6 at *
  generalize (a + b * I.ln (c * X2)) ^ k1 = X7 at *
  generalize eD1 : a + b * I.ln (c * X2) = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6 .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.heads], fun E _ =>
    rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_of_laws (InterpretationLaws.realWithHeads E) (PositiveScaleLaws.realWithHeads E)
      (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.heads rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6 .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ =>
      rubi03_01_04Rule007XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerReductionCopyFrom03_01_05Rule6_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (PositiveScaleLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_complex_integer_exponents : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_real : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_real_integer_exponents : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_complex_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion_holds_real_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansion, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_complex_integer_exponents : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_real : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion_holds_real_integer_exponents : rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansion, rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule014XPowerTimesPowerOfLinearInLogOfXPowerOverBinomialExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_complex_integer_exponents : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_real : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_real_integer_exponents : rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule023LinearPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_complex_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_real : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05_holds_real_integer_exponents : rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionCopyFrom03_01_05, rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate]) (by simp)
    rubi03_01_04Rule025BinomialPowerTimesPowerOfLinearInLogOfXPowerOverXExpansionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05_holds_real : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05_holds_real_integer_exponents : rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionCopyFrom03_01_05, rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate]) (by simp)
    rubi03_01_04Rule005XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfXPowerSubstitutionNondegenerate_holds_real_integer_exponents

