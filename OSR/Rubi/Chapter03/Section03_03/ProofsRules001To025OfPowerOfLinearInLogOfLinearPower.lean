module

public import OSR.Rubi.Chapter03.Section03.Lemmas
public import OSR.Rubi.Chapter03.Section03_03.StatedRules001To057
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.IntegrationFindings
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.Logarithmic
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.pow (.var "g") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "d")) (.var "x"))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["c", "d", "e", "f", "g"]
  conditions := [.eq (.var "c") (.app2 .mul (.int 2) (.var "d")),
    .eq (.app2 .add (.app2 .mul (.pow (.var "e") (.int 2)) (.var "f")) (.app2 .mul (.pow (.var "d") (.int 2)) (.var "g"))) (.int 0),
    .ne (.var "g") (.int 0)]
  priority := 19324
  description := "RUBI 3.3 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:14" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents {K : Type} [NontriviallyNormedField K] [CharZero K]
    (I : FieldInterpretation K) (op : IsOpen {z | I.lnDefined z}) :
    SubstitutionHolds I "x" rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.body rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.result
      rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.integrals rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.body (rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.integrals[0]!).2 (rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions[0]! ∈ rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate])
  have g1 := hc _ (show rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions[1]! ∈ rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate])
  have g2 := hc _ (show rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions[2]! ∈ rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.conditions by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate])
  rnorm [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate, Condition.Holds,Defined,eval,im,i2] at g0 g1 g2
  have ht := hF.self_of_nhds
  rnorm [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,im,i2] at hF ht ⊢
  let U := env "d"+env "e"*t
  have hu : U≠0 := by tauto
  let Q := env "f"+env "g"*t^2
  have hq : Q≠0 := by tauto
  have he : env "e"≠0 := by
    intro hz
    have d0 : env "d"=0 := by simpa [hz,g2] using g1
    apply hu; simp [U,hz,d0]
  have den : (1+ -(2*env "d"*U⁻¹))*U^2*env "g"=env "e"^2*Q := by
    field_simp [hu]
    dsimp [U,Q]
    grobner
  have nz : 1+ -(2*env "d"*U⁻¹) ≠ 0 := by intro hz; rw [hz] at den; simp [he,hq] at den
  have near : ∀ᶠ w in 𝓝 (U⁻¹), 1+ -(2*env "d"*w)≠0 :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id).neg).eventually_ne nz
  have hlog : I.lnDefined (2*env "d"*U⁻¹) := by rw [←g0]; tauto
  have nearLog : ∀ᶠ w in 𝓝 (U⁻¹), I.lnDefined (2*env "d"*w) :=
    (continuousAt_const.mul continuousAt_id).tendsto (op.mem_nhds hlog)
  have dU := (((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")).inv hu
  refine ⟨g2, hF.1.1, ⟨nearLog,near⟩, _, dU, ?_⟩
  rw [g0]
  change I.ln (2*env "d"*U⁻¹)*Q⁻¹ = -(env "e"*(env "g")⁻¹*(I.ln (2*env "d"*U⁻¹)*(1+ -(2*env "d"*U⁻¹))⁻¹)*(-(env "e"*1)/U^2))
  generalize I.ln (2*env "d"*U⁻¹) = L
  generalize 1+ -(2*env "d"*U⁻¹) = B at den nz ⊢
  field_simp [hu,hq,nz,g2]
  linear_combination L*den

theorem rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real isOpen_Ioi

theorem rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate.Holds .complex := rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex isOpen_ne

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.HoldsIn I := by
  refine Toolkit.rewriting_holds_with_common_factor (.pow (Toolkit.linearExpression "f" "g") (.var "q")) (.pow (Toolkit.linearExpression "d" "e") (.var "q"))
    (.pow (Toolkit.quotientOfVariables "e" "g") (.var "q")) (Toolkit.powerPOfAPlusBTimesLogarithmOfCTimesPowerN (Toolkit.linearExpression "d" "e")) rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.conditions (by decide) ?_
  intro env hc t h
  have he := hc (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator])
  have det := hc rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.conditions[0]! (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator])
  norm_num [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator, Condition.Holds, Defined, eval] at he det
  have eq : env "f" + env "g" * t = env "g" * (env "e")⁻¹ * (env "d" + env "e" * t) := by
    field_simp
    linear_combination det
  rcases hq : I.toInt? (env "q") with _ | q
  · simp [Defined, eval, hq] at h
  norm_num [Defined, Toolkit.linearExpression, eval, hq, eq, he] at h
  norm_num [Defined, Toolkit.linearExpression, Toolkit.quotientOfVariables, eval, Toolkit.toInt_neg_one, hq, he, eq, mul_zpow]
  grind -ring

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_real_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.Holds .real := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_complex_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator.Holds .complex := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionSplitNumerator_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution_holds_real_integer_exponents : rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.body (rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.integrals[0]!).2 (rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions[0]! ∈ rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions by simp [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution])
  have g1 := guards _ (show rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions[1]! ∈ rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions by simp [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution])
  normalise [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0 g1 source ⊢
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let u := f+g*t
  have pos : 0<c*(d+e*t) := source.1.self_of_nhds
  have nz : u≠0 := source.2.self_of_nhds
  have hn : g≠0 := by
    intro hz
    change env "g"=0 at hz
    have zc : env "c" = 0 := by
      apply (mul_eq_zero.mp (show env "c"*(env "e"*env "f"+ -(env "d"*env "g"))=0 by linarith [g1])).resolve_right g0
    simp [c,zc] at pos
  have idLog : 1 + c*e*u*g⁻¹ = c*(d+e*t) := by
    dsimp only [u,c,d,e,f,g] at *
    field_simp [hn]
    linear_combination g1
  have nearPos := Toolkit.eventually_pos_of_continuousAt (f:=fun y => 1+c*e*y*g⁻¹) (t:=u) (by fun_prop) (idLog ▸ pos)
  have nearNz := continuousAt_id.eventually_ne nz
  refine ⟨hn,⟨⟨hn,nearPos⟩,nearNz⟩,g,?_,?_⟩
  · simpa using (hasDerivAt_id t).const_mul g
  · change (env "a"+env "b"*Real.log (c*(d+e*t)))*u⁻¹ =
      g⁻¹*((env "a"+env "b"*Real.log (1+c*e*u*g⁻¹))*u⁻¹)*g
    rw [idLog]
    field_simp

theorem rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution_holds_complex_integer_exponents : rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.Holds .complex := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.body (rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.integrals[0]!).2 (rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions[0]! ∈ rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions by simp [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution])
  have g1 := guards _ (show rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions[1]! ∈ rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution.conditions by simp [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution])
  normalise [rubi03_03Rule005LinearInLogOfLinearOverLinearSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.complex] at g0 g1 source ⊢
  let c : ℂ := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let g := env "g"
  let u := f+g*t
  have pos : c*(d+e*t) ≠ 0 := mul_ne_zero source.1.1 source.1.2.self_of_nhds
  have nz : u≠0 := source.2.self_of_nhds
  have hn : g≠0 := by
    intro hz
    change env "g"=0 at hz
    have zc : env "c" = 0 := by
      apply (mul_eq_zero.mp (show env "c"*(env "e"*env "f"+ -(env "d"*env "g"))=0 by linear_combination g1 - hz)).resolve_right g0
    simp [c,zc] at pos
  have idLog : 1 + c*e*u*g⁻¹ = c*(d+e*t) := by
    dsimp only [u,c,d,e,f,g] at *
    field_simp [hn]
    linear_combination g1
  have nearPos := (show ContinuousAt (fun y : ℂ => 1+c*e*y*g⁻¹) u by fun_prop).eventually_ne (idLog ▸ pos)
  have nearNz := continuousAt_id.eventually_ne nz
  refine ⟨hn,⟨⟨hn,nearPos⟩,nearNz⟩,g,?_,?_⟩
  · simpa using (hasDerivAt_id t).const_mul g
  ·
    change (env "a"+env "b"*Complex.log (c*(d+e*t)))*u⁻¹ =
      g⁻¹*((env "a"+env "b"*Complex.log (1+c*e*u*g⁻¹))*u⁻¹)*g
    rw [idLog]
    field_simp

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment (s : String) : ℂ := if s="f" then 2 else if s="a" ∨ s="b" ∨ s="c" ∨ s="e" ∨ s="g" ∨ s="n" then 1 else 0

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- ∫ (f + g x)^q (a + b log(c (d + e x)^n)), when g (q + 1) ≠ 0 and n ≠ 0 -/
def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:7"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n"))))))) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.pow (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0), .ne (.var "q") (.int (-1)),
    .ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9151
  description := "∫ (f + g x)^q (a + b log(c (d + e x)^n)), when g (q + 1) ≠ 0 and n ≠ 0"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:7" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#7"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology
open OSR.Toolkit

/-- counterexample: At −1 the source is defined on a neighbourhood. The complex logarithm has limiting values πi and −πi on the two lips. The resulting primitive takes different limiting values there. Residual functions can be chosen affine with their prescribed slopes at this point. -/
theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_not_holds_complex_integer_exponents : ¬ rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .complex := by
  have cs : ∀ g ∈ rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions, g.Holds FieldInterpretation.complex rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment := by
    norm_num [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Condition.Holds, Defined, eval, FieldInterpretation.complex]
  have dom : ∀ᶠ w in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment "x" w) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body := by
    filter_upwards [eventually_ne_nhds (by norm_num : (-1:ℂ) ≠ 0)] with w hw
    norm_num [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.complex, hw]
  apply not_holds_complex_across_log_cut rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate rfl rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment _ cs dom
  · intro k hc
    norm_num [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.sampleAssignment,assignmentWithIntegralValues, eval, FieldInterpretation.complex] at hc
    let P (p : ℂ × ℂ) := (2 + p.1) * (1 + p.2) + -((p.1 + 1) * k "I1")
    have eq := Toolkit.equal_values_across_log_cut P (by dsimp [P]; fun_prop) hc
    dsimp only [P] at eq
    have nonzero := mul_ne_zero (show (Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    generalize (Real.pi:ℂ)*Complex.I = u at eq nonzero
    apply nonzero
    linear_combination (1/2:ℂ)*eq
  · intro i hi
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate] at hi
    subst i
    rfl

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_add_one _root_.OSR.Toolkit.intValue_complex_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

def Section03_03.conditionBOrEIsZero : Condition := .or (.eq (.var "b") (.int 0)) (.eq (.var "e") (.int 0))

def rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase : CalculusRule := { rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate with
  id := rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.id ++ "ConstantLogCase"
  conditions := rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions ++ [Section03_03.conditionBOrEIsZero] }

theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_complex_integer_exponents : rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env guards t source
  have hc (g : Condition) (hg : g ∈ rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions) := guards g (List.mem_append_left _ hg)
  have extra := guards Section03_03.conditionBOrEIsZero (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase])
  simp [Section03_03.conditionBOrEIsZero,Condition.Holds,Defined,eval,FieldInterpretation.complex] at extra
  change ∀ᶠ z in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" z) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body at source
  have hF := source

  have hm1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "q") (.int (-1))) (by normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN0
  have hN1 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN1
  have hN2 := hc (.ne (.var "n") (.int 0)) (by normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  normalise [Condition.Holds, Defined, eval, FieldInterpretation.complex, h2] at hN2
  rcases hk_q : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_q] at h
  have h_q : env "q" = (k : ℂ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hm1, hk_q, hk_n] at h
  have h_n : env "n" = (i : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "q" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN2; rw [h_n, h]; simp
  have hBne : ∀ w, env "c" * (env "d" + env "e" * w) ^ i ≠ 0 → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact h rfl
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ env "c" * (env "d" + env "e" * w) ^ i ≠ 0 := by
    intro w h
    normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, hk_q, hk_n] at h
    exact ⟨h.1, mul_ne_zero h.2.2.1 h.2.2.2⟩
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    normalise [Defined, eval, FieldInterpretation.complex, hk_q, e1, hm1]
    exact ⟨fun h => h1 (by omega), hBne w h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    normalise [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.complex, assignmentWithIntegralValues, hk_n, e1, hm1, hN1]
    exact ⟨fun h => h1 (by omega), fun _ => hBne w h2', (mul_ne_zero_iff.mp h2')⟩
  · simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hpos⟩ := hD t hF.self_of_nhds
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hK : (k:ℂ)+1≠0 := by simpa [h_q] using hN1.2
    rcases extra with hb | he
    · have hp := Section03.hasDerivAt_linear_power_primitive (env "f") (env "g") (env "a") t k hFk hN1.1 hK
      simpa [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,assignmentWithIntegralValues,e1,hk_q,hk_n,hm1,hb,h_q] using hp
    · have hp := Section03.hasDerivAt_linear_power_primitive (env "f") (env "g") (env "a"+env "b"*Complex.log (env "c"*(env "d")^i)) t k hFk hN1.1 hK
      simpa [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate,eval,FieldInterpretation.complex,assignmentWithIntegralValues,e1,hk_q,hk_n,hm1,he,h_q] using hp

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hN0 := hc (.ne (.var "q") (.int (-1))) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN0
  have hN1 := hc (.ne (.app2 .mul (.var "g") (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN1
  have hN2 := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h2] at hN2
  rcases hk_q : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q] at h
  have h_q : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_n] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have e1 : intValue? (env "q" + 1) = some (k + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have hi0 : i ≠ 0 := by intro h; apply hN2; rw [h_n, h]; simp
  have hBne : ∀ w, 0 < env "c" * (env "d" + env "e" * w) ^ i → (env "d" + env "e" * w) ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact lt_irrefl 0 h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      (k < 0 → ¬(env "f" + env "g" * w) = 0) ∧ 0 < env "c" * (env "d" + env "e" * w) ^ i := by
    intro w h
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_q, hk_n] at h
    first | exact ⟨h.1, h.2.2⟩ | exact ⟨h.1, h.2⟩ | tauto
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hk_q, e1, hm1]
    exact ⟨fun h => h1 (by omega), hBne w h2'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hD w hw
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, e1, hm1, hN1]
    exact ⟨fun h => h1 (by omega), fun _ => hBne w h2', h2'⟩
  · simp only [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    obtain ⟨hF0, hpos⟩ := hD t hF.self_of_nhds
    have hD0 := hBne t hpos
    have hFk : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k := by
      by_cases h : k < 0
      · exact Or.inl (hF0 h)
      · exact Or.inr (by omega)
    have hFk1 : (env "f" + env "g" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      rcases hFk with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" + env "g" * w) ^ (k + 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) * (env "g" * (env "q" + 1))⁻¹ +
          -1 * env "b" * env "e" * env "n" * (env "g" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_n, e1, hm1, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun]
    have hFd : HasDerivAt (fun w => (env "f" + env "g" * w)) (env "g") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ hFk1) hFd
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hpos).comp t hDd
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    refine (((hFp.mul hΛ).mul_const _).add (hΦ.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    simp [rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_q, hk_n, e1, hm1]
    rw [Toolkit.real_zpow_succ_of _ _ hFk]
    simp only [h_q, h_n] at *
    try casesm* _ ∧ _
    first | (field_simp; ring) | (trace_state; sorry)

end

section
open OSR OSR.Calculus

/-- integration.rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase over ℝ: its conditions extend those of its parent, proved over ℝ. -/
theorem rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase_holds_real_integer_exponents : rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.body rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerateConstantLogCase.integrals
  intro env hc t hF
  exact (show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals from rubi03_03Rule007LinearPowerTimesLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents) env
    (fun c h => hc c (List.mem_append_left _ h)) t hF

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n", "p"]
  conditions := [.ne (.var "e") (.int 0)]
  priority := 19003
  description := "RUBI 3.3 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:1" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#1"

/-- integration.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "f") (.var "x")) (.pow (.var "d") (.int (-1)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19645
  description := "RUBI 3.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:2" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#2"

/-- integration.rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:20"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "x")) (.pow (.var "e") (.int (-1)))) (.var "q")) (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "i"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "i") (.var "x")) (.pow (.var "e") (.int (-1))))) (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "n", "p", "q", "r"]
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .or (.int (.var "p")) (.int (.var "r")),
    .or (.int (.var "p")) (.gt (.var "r") (.int 0)),
    .or (.gt (.var "p") (.int 0)) (.int (.var "r")),
    .or (.gt (.var "p") (.int 0)) (.gt (.var "r") (.int 0)),
    .int (.app2 .mul (.int 2) (.var "r")),
    .ne (.var "e") (.int 0)]
  priority := 19069
  description := "RUBI 3.3 #20"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:20" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#20"

/-- rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy with NeQ[Multiply[g, r, Add[q, 1]], 0]; NeQ[n, 0] -/
def rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:22"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e")) (.var "n")) (.var "p")) (.pow (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.pow (.var "x") (.var "r")))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n", "q", "r", "p"]
  conditions := [.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.var "q") (.int (-1)),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 9003
  description := "rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy with NeQ[Multiply[g, r, Add[q, 1]], 0]; NeQ[n, 0]"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:22" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#22"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy with NeQ[Multiply[b, e, n, Add[p, 1]], 0]; NeQ[Multiply[b, n, Add[p, 1]], 0] -/
def rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate"; legacyId := some "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:12"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "q") (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g")))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1)))), ("I2", .app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.app2 .add (.var "p") (.int 1))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "n", "p", "q"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0), .gt (.int (-1)) (.var "p"), .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 9243
  description := "rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopy with NeQ[Multiply[b, e, n, Add[p, 1]], 0]; NeQ[Multiply[b, n, Add[p, 1]], 0]"
  provenance := Section03.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p:12" "3 Logarithms/3.3 u (a+b log(c (d+e x)^n))^p.m#12"

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ord : ∀ (x y : ℤ), FieldInterpretation.real.lt (x : ℝ) (y : ℝ) → x < y := by
    intro x y h
    have h' : FieldInterpretation.real.lt ((x : ℚ) : ℝ) ((y : ℚ) : ℝ) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hA0 := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "e")) (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hA1 := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA1
  rcases hk_q : intValue? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, -Real.log_eq_zero] at h
  have h_q : env "q" = (kq : ℝ) := (intValue?_eq_some_iff _ _).1 hk_q
  rcases hk_n : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_n, -Real.log_eq_zero] at h
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm1, hk_q, hk_n, hk_p, -Real.log_eq_zero] at h
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have g_hkq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  have hkq : 0 < kq := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkq; simp only [h_q] at g_hkq
    exact ord _ _ (by push_cast; simpa using g_hkq)
  have g_hkp := hc (.gt (.int (-1)) (.var "p")) (by simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  have hkp : kp < -1 := by
    simp only [Condition.Holds, Defined, eval, true_and] at g_hkp; simp only [h_p] at g_hkp
    exact ord _ _ (by push_cast; simpa using g_hkp)
  have hi0 : i ≠ 0 := by intro h; simp [h_n, h] at hA0
  have eq1 : intValue? (env "q" + -1 * 1) = some (kq - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have eq1' : intValue? (env "q" + -1) = some (kq - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have ep1 : intValue? (env "p" + 1) = some (kp + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hq0 : ¬ kq < 0 := by omega
  have hq1 : ¬ kq - 1 < 0 := by omega
  have hD : ∀ w : ℝ, 0 < env "c" * (env "d" + env "e" * w) ^ i → env "d" + env "e" * w ≠ 0 := by
    intro w h h0; rw [h0, zero_zpow i hi0, mul_zero] at h; exact lt_irrefl 0 h
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body →
      0 < env "c" * (env "d" + env "e" * w) ^ i ∧ (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) ≠ 0 := by
    intro w h
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero, hq0] at h
    first | exact ⟨h.1.2, h.2 (by omega)⟩ | exact ⟨h.1.2.2, h.2 (by omega)⟩ | exact ⟨h.1.2, h.2.2 (by omega)⟩ | (trace_state; sorry)
  refine ⟨fun i' hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · obtain ⟨h1, h2'⟩ := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero, hq0, hq1, h1, h2', hD w h1]
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h2'⟩ := hBody w hw
    simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero, hq0, h1, h2', hD w h1, hA0, hA1]
  · simp only [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨hpos, hM0⟩ := hBody t hF.self_of_nhds
    have hD0 := hD t hpos
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t) ^ (kq - 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp + 1)) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" + env "g" * t) ^ kq * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (kp + 1)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body = (env "f" + env "g" * t) ^ kq * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ kp := by
      simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => (env "d" + env "e" * w) * (env "f" + env "g" * w) ^ kq * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) ^ (kp + 1) * (env "b" * env "e" * env "n" * (env "p" + 1))⁻¹ +
          env "q" * (env "e" * env "f" + -1 * env "d" * env "g") * (env "b" * env "e" * env "n" * (env "p" + 1))⁻¹ * Φ "I1" w +
          -1 * (env "q" + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hk_q, hk_p, hk_n, eq1, eq1', ep1, hm1, h2, -Real.log_eq_zero, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hDd : HasDerivAt (fun w => (env "d" + env "e" * w)) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hFd : HasDerivAt (fun w => (env "f" + env "g" * w)) (env "g") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have hFp := HasDerivAt.comp t (hasDerivAt_zpow kq _ (Or.inr (by omega))) hFd
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hpos).comp t hDd
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    have hΛp := HasDerivAt.comp t (hasDerivAt_zpow (kp + 1) _ (Or.inl hM0)) hΛ
    refine (((((hDd.mul hFp).mul hΛp).mul_const _).add (hΦ1'.const_mul _)).add (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply, add_sub_cancel_right]
    rw [zpow_add_one₀ hM0, show (env "f" + env "g" * t) ^ kq = (env "f" + env "g" * t) ^ (kq - 1) * (env "f" + env "g" * t) by rw [← Toolkit.real_zpow_succ_of _ _ (Or.inr (by omega)), sub_add_cancel],
      div_eq_mul_inv]
    generalize (env "f" + env "g" * t) ^ (kq - 1) = Fk
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ kp = Mp
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = M
    generalize hDe : (env "d" + env "e" * t) = D at hD0 ⊢
    simp only [h_q, h_p, h_n] at *
    casesm* _ ∧ _
    field_simp
    subst hDe
    push_cast
    ring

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
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.conditions rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.body rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.result rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals := by
  intro env hc t hF
  have hmq := (hc (.eq (.var "m") (.var "q")) (by simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting])).2.2
  simp [eval] at hmq
  rcases hkq : I.toInt? (env "q") with _ | kq
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, eval, hkq] at h
  rcases hkp : I.toInt? (env "p") with _ | kp
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, eval, hkp] at h
  have key : ∀ w : 𝕜, w ≠ 0 → w ^ kq * (env "f" + env "g" * w⁻¹) ^ kq = (env "g" + env "f" * w) ^ kq :=
    fun w hw => by rw [← mul_zpow]; congr 1; field_simp; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp] at hw ⊢
    have hw0 : w ≠ 0 := by tauto
    refine ⟨fun hk h0 => ?_, by tauto⟩
    have h1 : env "f" + env "g" * w⁻¹ = 0 := by
      rw [show env "f" + env "g" * w⁻¹ = (env "g" + env "f" * w) * w⁻¹ by field_simp; ring,
        h0, zero_mul]
    tauto
  · exact Eventually.of_forall fun _ => by simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, assignmentWithIntegralValues]
  · simp only [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals.map (·.1)) Φ "x" w)
        rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.result) = Φ "I1" := by
      funext w; simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    have ht0 : t ≠ 0 := by
      have h := hF.self_of_nhds
      simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, Defined, eval, Toolkit.toInt_neg_one I] at h
      tauto
    simp [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, eval, Toolkit.toInt_neg_one I, hmq, hkq, hkp]
    exact Or.inl (key t ht0).symm

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_real_integer_exponents : rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.Holds .real := rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_complex_integer_exponents : rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.Holds .complex := rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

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
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section
set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.3 #15**, in an interpretation whose logarithm adds when the first
factor is positive. -/
theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜)
    (hpos : ∀ p : 𝕜, I.lt 0 p → p ≠ 0 ∧ I.lnDefined p)
    (hsplit : ∀ p q : 𝕜, I.lt 0 p → I.lnDefined (p * q) →
      I.lnDefined q ∧ I.ln (p * q) = I.ln p + I.ln q) :
    ReductionHolds I "x" rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.conditions rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.body rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.result
      rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.integrals := by
  intro env hc t hF
  have hgt := hc (.gt (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1))))
    (.int 0)) (by simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion])
  obtain ⟨hpd, -, hlt⟩ := hgt
  simp [Defined, eval, Toolkit.toInt_neg_one] at hpd hlt
  have hd : env "d" ≠ 0 := hpd.2
  have hP := hpos _ hlt
  have hD : ∀ w, Defined I (Function.update env "x" w) rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.body →
      env "d" + env "e" * w ≠ 0 ∧ I.lnDefined (env "c" * (env "d" + env "e" * w)⁻¹) ∧
        env "f" + env "g" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  have h2 : (2 : 𝕜) ≠ 0 := hpd.1
  have key : ∀ w, env "d" + env "e" * w ≠ 0 → env "c" * (env "d" + env "e" * w)⁻¹ =
      env "c" * ((env "d")⁻¹ * 2⁻¹) * (2 * env "d" * (env "d" + env "e" * w)⁻¹) := by
    intro w hw
    field_simp
    try ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    filter_upwards [hF] with w hw
    obtain ⟨h1, h2, h3⟩ := hD w hw
    have hq := (hsplit _ _ hlt (by rw [← key w h1]; exact h2)).1
    rcases hi with rfl | rfl <;> simp [Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two, h1, h3, hd]
    exact hq
  · exact Eventually.of_forall fun _ => by
      simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, hd, hP.2]
      exact h2
  · simp only [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.integrals.map (·.1)) Φ "x" w)
        rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.result) = fun w =>
          (env "a" + env "b" * I.ln (env "c" * ((env "d")⁻¹ * 2⁻¹))) * Φ "I1" w +
            env "b" * Φ "I2" w := by
      funext w
      simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one]
    rw [hfun]
    refine ((hΦ.1.const_mul _).add (hΦ.2.const_mul _)).congr_deriv ?_
    obtain ⟨h1, h2, h3⟩ := hD t hF.self_of_nhds
    have hs := hsplit _ _ hlt (by rw [← key t h1]; exact h2)
    simp [rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [key t h1, hs.2]
    ring

theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.Holds .real := by
  refine rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real (fun p hp => ?_) (fun p q hp hpq => ?_)
  · simp only [FieldInterpretation.real] at hp ⊢
    exact ⟨hp.ne', hp⟩
  · simp only [FieldInterpretation.real] at hp hpq ⊢
    have hq : 0 < q := pos_of_mul_pos_right hpq hp.le
    exact ⟨hq, Real.log_mul hp.ne' hq.ne'⟩

theorem rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion.Holds .complex := by
  refine rubi03_03Rule015LinearInLogOfOneOverLinearOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex (fun p hp => ?_) (fun p q hp hpq => ?_)
  · simp only [FieldInterpretation.complex] at hp ⊢
    obtain ⟨-, him, hre⟩ := hp
    have hp0 : p ≠ 0 := fun h => by simp [h] at hre
    exact ⟨hp0, hp0⟩
  · simp only [FieldInterpretation.complex] at hp hpq ⊢
    obtain ⟨-, him, hre⟩ := hp
    simp only [Complex.zero_re] at hre
    have hpr : p = ((p.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [him])
    have hq : q ≠ 0 := right_ne_zero_of_mul hpq
    refine ⟨hq, ?_⟩
    rw [hpr, Complex.log_ofReal_mul hre hq, Complex.ofReal_log hre.le]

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

/-- RUBI 3.3 #1: `x ↦ d + e x`. -/
theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
      rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs :=
  substitutionHolds_cPlusDTimesX (I := I) (rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) (c := "d") (d := "e")
    (by decide) (by decide) (by decide) (fun env hcs => by
      simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]))

theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .real := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .complex := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.Toolkit

/-- RUBI rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate: `x ↦ d + e x`, up to identities on 1 subterm. -/
theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
      rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions, k.Holds I env) → env "e" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body (rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) (c := "d") (d := "e")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hzd : env "d" ≠ 0 := by
        simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "d") (.int 0)) (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))] ((.app2 .mul (.pow (.var "y1") (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "d" "e")] (rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "d") (.int (-1)))))] ((.app2 .mul (.pow (.var "y1") (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil)
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (-w) * hr0
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl
        simp [Defined, eval, hm1, hzd])

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .real := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .complex := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

/-- RUBI rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate: `x ↦ d + e x`, up to identities on 2 subterms. -/
theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) :
    SubstitutionHolds I "x" rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
      rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  have hd0 : ∀ env : String → 𝕜, (∀ k ∈ rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions, k.Holds I env) → env "e" ≠ 0 :=
    fun env hcs => by simpa [Condition.Holds, Defined, eval] using hcs (.ne (.var "e") (.int 0)) (by simp [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
  exact substitutionHolds_cPlusDTimesX_of_equal_values (I := I) rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body (rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) (c := "d") (d := "e")
    (by decide) (by decide) (by decide) hd0 (fun env hcs w => by
      have hd := hd0 env hcs
      have hr0 := hcs (.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)) (by simp [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate])
      simp [Condition.Holds, Defined, eval] at hr0
      have e1 : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body = Expr.subst [("y1", (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x")))), ("y2", (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))))] ((.app2 .mul (.app2 .mul (.pow (.var "y1") (.var "q")) (.pow (.var "y2") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))) := by rfl
      have e2 : Expr.subst [("x", cPlusDTimesX "d" "e")] (rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals.head!.2) =
          Expr.subst [("y1", (.app2 .mul (.app2 .mul (.var "g") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "e") (.int (-1))))), ("y2", (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.var "e") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "i"))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "i") (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "e") (.int (-1))))))] ((.app2 .mul (.app2 .mul (.pow (.var "y1") (.var "q")) (.pow (.var "y2") (.var "r"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "n")))))) (.var "p")))) := by rfl
      rw [e1, e2]
      apply defined_and_eval_subst_congr
      · refine (List.Forall₂.cons ⟨rfl, ?_⟩ (List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil))
        · simp [eval, Function.update, hm1]
          field_simp
          linear_combination (1) * hr0
        · simp [eval, Function.update, hm1]
          field_simp
          first
          | ring
      · intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl <;> simp [Defined, eval, hm1, hd])

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .real := rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.Holds .complex := rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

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

/-- **3.3 #22** with `m = r - 1`, `g r (q + 1) ≠ 0`, `n ≠ 0` and `p > 0`, over ℝ:
`d/dx (f + g xʳ)^(q+1) = (q + 1) g r x^(r-1) (f + g xʳ)^q`. -/
theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body
    rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hW : env "g" * env "r" * (env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "g") (.var "r")) (.app2 .add (.var "q") (.int 1))) (.int 0)) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hn0 : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hmr : env "m" = env "r" + -1 * 1 := by
    have h := hc (.eq (.var "m") (.app2 .add (.var "r") (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hg := hc (.gt (.var "p") (.int 0)) (by simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate])
  rcases hkm : intValue? (env "m") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkr : intValue? (env "r") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr] at h
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq] at h
  rcases hkn : intValue? (env "n") with _ | i
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn] at h
  rcases hkp : intValue? (env "p") with _ | s
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp] at h
  have h_m : env "m" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have h_r : env "r" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkr
  have h_q : env "q" = (q : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have h_n : env "n" = (i : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have h_p : env "p" = (s : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hkj : k = j - 1 := by
    have : (k : ℝ) = (j : ℝ) - 1 := by rw [← h_m, ← h_r, hmr]; ring
    exact_mod_cast this
  subst hkj
  have hs : 0 < s := by
    simp only [Condition.Holds, Defined, eval, true_and] at hg
    rw [h_p] at hg
    have h' : FieldInterpretation.real.lt ((((0 : ℤ)) : ℚ) : ℝ) ((s : ℚ) : ℝ) := by
      rw [Rat.cast_intCast, Rat.cast_intCast]; simpa using hg
    exact_mod_cast (FieldInterpretation.real_lt_ratCast_iff _ _).1 h'
  have hi0 : i ≠ 0 := by
    intro h; apply hn0; rw [h_n, h]; simp
  have hq1 : q + 1 ≠ 0 := by
    intro h; apply hW; rw [h_q, show (q : ℝ) = -1 by exact_mod_cast (by omega : q = -1)]; ring
  have hs0 : ¬ s < 0 := by omega
  have hs1 : ¬ s - 1 < 0 := by omega
  have e1 : intValue? (env "q" + 1) = some (q + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_q]; push_cast; ring)
  have e2 : intValue? (env "p" + -1 * 1) = some (s - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have e2' : intValue? (env "p" + -1) = some (s - 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_p]; push_cast; ring)
  have hBne : ∀ w, 0 < env "c" * (env "d" + env "e" * w) ^ i → env "d" + env "e" * w ≠ 0 := by
    intro w h h0
    rw [h0, zero_zpow i hi0, mul_zero] at h
    exact lt_irrefl 0 h
  have hW' := hW
  simp only [ne_eq, mul_eq_zero, not_or] at hW'
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp, hs0] at hw
    simp [Defined, eval, FieldInterpretation.real, hkr, hkn, e1, e2, e2', hm1, hs1]
    exact ⟨⟨⟨hw.1.2.1, fun h => hw.1.2.2 (by omega)⟩, hw.2⟩, hBne w hw.2.2⟩
  · filter_upwards [hF] with w hw
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp, hs0] at hw
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkr, hkn, hkp, e1, hm1, hs0]
    exact ⟨⟨⟨hw.1.2.1, fun h => hw.1.2.2 (by omega)⟩, hw.2⟩, hW'⟩
  · simp only [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hw := hF.self_of_nhds
    simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp, hs0] at hw
    obtain ⟨⟨-, hj0, hV⟩, -, hpos⟩ := hw
    have hx : t ≠ 0 ∨ 0 ≤ j := by
      by_cases h : j < 0
      · exact Or.inl (hj0 h)
      · exact Or.inr (by omega)
    have hV0 : (env "f" + env "g" * t ^ j) ≠ 0 ∨ 0 ≤ q := by
      by_cases h : q < 0
      · exact Or.inl (hV h)
      · exact Or.inr (by omega)
    have hV1 : (env "f" + env "g" * t ^ j) ≠ 0 ∨ 0 ≤ q + 1 := by
      rcases hV0 with h | h
      · exact Or.inl h
      · exact Or.inr (by omega)
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" + env "g" * t ^ j) ^ (q + 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (s - 1) * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkr, hkn, e1, e2, e2', hm1]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body = t ^ (j - 1) * (env "f" + env "g" * t ^ j) ^ q * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ s := by
      simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, hkm, hkr, hkq, hkn, hkp]
    set Wi := (env "g" * env "r" * (env "q" + 1))⁻¹ with hWi_def
    have hWW : env "g" * env "r" * (env "q" + 1) * Wi = 1 := by rw [hWi_def]; exact mul_inv_cancel₀ hW
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals.map (·.1)) Φ "x" w) rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result) =
        fun w => (env "f" + env "g" * w ^ j) ^ (q + 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * w) ^ i)) ^ s * Wi + -1 * env "b" * env "e" * env "n" * env "p" * Wi * Φ "I1" w := by
      funext w
      simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkr, hkn, hkp, e1, hm1, hWi_def]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hVd : HasDerivAt (fun w => (env "f" + env "g" * w ^ j)) (env "g" * ((j : ℝ) * t ^ (j - 1))) t :=
      ((hasDerivAt_zpow j t hx).const_mul (env "g")).const_add (env "f")
    have hVq := HasDerivAt.comp t (hasDerivAt_zpow (q + 1) _ hV1) hVd
    have hBd : HasDerivAt (fun w => env "d" + env "e" * w) (env "e") t := by
      simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
    have hL := (Toolkit.hasDerivAt_log_monomial (env "c") (env "d" + env "e" * t) i hpos).comp t hBd
    have hΛ := (hL.const_mul (env "b")).const_add (env "a")
    have hΛs := HasDerivAt.comp t (hasDerivAt_zpow s _ (Or.inr (by omega))) hΛ
    refine (((hVq.mul hΛs).mul_const Wi).add (hΦ'.const_mul (-1 * env "b" * env "e" * env "n" * env "p" * Wi))).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have hV2 : (env "f" + env "g" * t ^ j) ^ (q + 1) = (env "f" + env "g" * t ^ j) ^ q * (env "f" + env "g" * t ^ j) := Toolkit.zpow_add_one_of _ _ hV0
    have hΛ2 : (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ s = (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (s - 1) * (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) := by
      rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
    rw [hV2, hΛ2, div_eq_mul_inv]
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) ^ (s - 1) = L1
    generalize (env "a" + env "b" * Real.log (env "c" * (env "d" + env "e" * t) ^ i)) = Lv
    generalize (env "f" + env "g" * t ^ j) ^ q = Vq
    generalize t ^ (j - 1) = P
    generalize (env "d" + env "e" * t)⁻¹ = Bi
    clear_value Wi
    simp only [h_r, h_q, h_n, h_p] at hWW ⊢
    push_cast
    linear_combination (Vq * P * L1 * Lv) * hWW

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.3 #11: rewriting as the same integral. -/
theorem rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_03Rule011LinearPowerOverLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 3.3 #13: rewriting as the same integral. -/
theorem rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.conditions
      rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.body rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.result
      rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_real : rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_complex : rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi03_03Rule013LinearPowerTimesPowerOfLinearInLogOfLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 3.3 #22: raising `q` by 1 and lowering `p` by 1. -/
theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result
      rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := lc.ln_ne _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * P.pow x r) (q + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + (-1)) :=
    hbf.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d + e * x = 0 ∨ P.powDefined (d + e * x) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf] with x hba hbb hbc hbd hbe hbf
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero _ _ hbd
    have hbf0 := K.ne_zero _ _ hbf
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => f + g * P.pow v r) hd1.self_of_nhds
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln
    (c * P.pow (d + e * v) n)) hbf.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n)
    (lc.ln _ hbe.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbd.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p / (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbf0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbf0)).symm
  have hp2 : P.pow (f + g * P.pow t r) (q + 1) = P.pow (f + g * P.pow t r) q * (f + g * P.pow t r)
    ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (r + (-1)) = P.pow t r / t ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 r (r + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbf hd1 hd2 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize P.pow (f + g * P.pow t r) (q + 1) = W3 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * P.pow t r) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize P.pow t (r + (-1)) = W6 at *
  generalize P.pow t r = W7 at *
  generalize hz3 : f + g * W7 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  generalize hz6 : a + b * ln1 = z6 at *
  generalize hw1 : q + 1 = w1 at *
  field_simp
  subst hw1 hz3 hz4 hz6
  grind

theorem rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real : rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule025XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real

/-- 3.3 #12: splitting into two integrals. -/
theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.conditions
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.body rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.result
      rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hn1, hl1, ho1, ⟨⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩, ⟨hn6, hn7⟩, hn8⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.ln (c * P.pow (d + e * x) n)) (p + 1) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_id' t).const_mul _).const_add _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => f + g * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.ln (c * P.pow (d + e * v) n)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow (d + e * v) n) (lc.ln _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => d + e * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = P.pow
    (a + b * I.ln (c * P.pow (d + e * t) n)) p * (a + b * I.ln (c * P.pow (d + e * t) n)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbd0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f + g * t) (q + (-1)) = P.pow (f + g * t) q / (f + g * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W2 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) (q + (-1)) = W3 at *
  generalize P.pow (f + g * t) q = W4 at *
  generalize P.pow (d + e * t) n = W5 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  generalize hw1 : e * f + -(d * g) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz4
  grind

theorem rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_real : rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule012LinearPowerTimesPowerOfLinearInLogOfLinearPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 3.3 #1: rewriting as another integral. -/
theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
      rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result
      rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := lc.ln_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hba.self_of_nhds
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp_div (f := fun x => x) hba.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbb.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow x n) (lc.ln _ hbb.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => x) hba.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  clear hu1 hu2 hu3 hba hbb hbc h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (d + e * t) n = W2 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz3 : a + b * ln1 = z3 at *
  field_simp

theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.3 #2: rewriting as another integral. -/
theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
      rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result
      rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "n" = n, env "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := lc.ln_ne _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (f * x * d⁻¹) q :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (f * (d + e * t) * d⁻¹) q
      have hw := hba.self_of_nhds
      rw [show f + g * t = f * (d + e * t) * d⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbb.self_of_nhds
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp_div (f := fun x => x) hbb.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbc.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow x n) (lc.ln _ hbc.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => x) hbb.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : f * (d + e * t) * d⁻¹ = f + g * t := by
    field_simp
    grind
  simp only [ha1]
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) q = W2 at *
  generalize P.pow (d + e * t) n = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + e * t = z2 at *
  generalize hz4 : a + b * ln1 = z4 at *
  field_simp

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

/-- 3.3 #20: rewriting as another integral. -/
theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (lc : LogDerivativeLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
      rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result
      rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "i" = i, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, -, hio1, -, -, hi1, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := lc.ln_ne _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (g * x * e⁻¹) q :=
    (((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined (g * (d + e * t) * e⁻¹) q
      have hw := hba.self_of_nhds
      rw [show f + g * t = g * (d + e * t) * e⁻¹ by field_simp; grind] at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu2 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined ((e * h + (-(d * i))) * e⁻¹ + i * x * e⁻¹) r :=
    ((((hasDerivAt_id' (d + e * t)).const_mul _).mul_const _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ (by
      show P.powDefined ((e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹) r
      have hw := hbb.self_of_nhds
      rw [show h + i * t = (e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹ by field_simp; grind]
        at hw
      exact K.defined_of_eq_add_int (0) hw (by push_cast; ring)))
  have hu3 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined x n :=
    K.defined_nhds _ _ hbc.self_of_nhds
  have hu4 : ∀ᶠ x in 𝓝 (d + e * t), I.lnDefined (c * P.pow x n) :=
    ((K.hasDerivAt_comp_div (f := fun x => x) hbc.self_of_nhds (hasDerivAt_id' (d + e * t))).const_mul
      _).continuousAt.eventually
      (lc.nhds _ hbd.self_of_nhds)
  have hu5 : ∀ᶠ x in 𝓝 (d + e * t), P.powDefined (a + b * I.ln (c * P.pow x n)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * P.pow x n) (lc.ln _ hbd.self_of_nhds)
      ((K.hasDerivAt_comp_div (f := fun x => x) hbc.self_of_nhds
      (hasDerivAt_id' (d + e * t))).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbe.self_of_nhds)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => d + e * v) h1 (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).congr_deriv ?_
  have ha1 : g * (d + e * t) * e⁻¹ = f + g * t := by
    field_simp
    grind
  have ha2 : (e * h + (-(d * i))) * e⁻¹ + i * (d + e * t) * e⁻¹ = h + i * t := by
    field_simp
    grind
  simp only [ha1, ha2]
  clear hu1 hu2 hu3 hu4 hu5 hba hbb hbc hbd hbe h1
  generalize P.pow (a + b * I.ln (c * P.pow (d + e * t) n)) p = W1 at *
  generalize I.ln (c * P.pow (d + e * t) n) = ln1 at *
  generalize P.pow (f + g * t) q = W2 at *
  generalize P.pow (h + i * t) r = W3 at *
  generalize P.pow (d + e * t) n = W4 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : h + i * t = z2 at *
  generalize hz3 : d + e * t = z3 at *
  generalize hz5 : a + b * ln1 = z5 at *
  field_simp

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real LogDerivativeLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.conditions rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.body rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.result rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "q" = q, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨H1, Hg1, H2, ⟨k1, hi1⟩, ⟨k2, hi2⟩, -, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : p = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi2
  obtain ⟨H10, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.shift (v := f + g * x) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (f + g
      * x) ((k2 : 𝕜) / 2) * (f + g * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f + g * x) (e := (k2 : 𝕜) / 2 + 1 + -1) (r := P.pow (f + g
      * x) ((k2 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := d + e * x) (e := n + -1) (r := P.pow (d + e * x) n * (d + e
      * x)⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hp4 := L.shift (v := a + b * I.ln (c * P.pow (d + e
      * x) n)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow (a + b * I.ln (c * P.pow (d + e
      * x) n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c * P.pow (d + e * x) n))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.ln (c * P.pow (d + e * x) n)) (e := (k1 : 𝕜) / 2 + -1
      * 1) (r := P.pow (a + b * I.ln (c * P.pow (d + e * x) n)) ((k1 : 𝕜) / 2) * (a + b * I.ln (c
      * P.pow (d + e * x) n))⁻¹) 1 (-1) H13 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp4.2, hp5.2]
  have hn1 : (k2 : 𝕜) + 2 ≠ 0 := fun h => (sub_ne_zero.2 H2) (by linear_combination (1 / 2) * h)
  have hn2 : g * ((k2 : 𝕜) / 2 + 1) ≠ 0 := by
    rw [show g * ((k2 : 𝕜) / 2 + 1) = (1 / 2) * g * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (hn1)
  refine ⟨⟨⟨hp1.1, ⟨H11, H12⟩, hp5.1⟩, (L.pow.ne_zero _ _ H11)⟩, ⟨⟨⟨⟨hp1.1, ⟨H11, H12⟩, H13⟩, hn2⟩,
      hn2⟩, fun _ => FunctionHasDerivativeAt.ln lc H12 rfl⟩, ?_⟩
  have hx1 : P.pow (d + e * x) n ≠ 0 := (L.pow_ne H11)
  have hx2 : a + b * I.ln (c * P.pow (d + e * x) n) ≠ 0 := (L.pow.ne_zero _ _ H13)
  have hx3 : d + e * x ≠ 0 := (L.pow.ne_zero _ _ H11)
  have hn3 : (k2 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k2 : 𝕜) / 2 + 1 = (1 / 2) * ((k2 : 𝕜) + 2) by (field_simp)]
    exact mul_ne_zero (by norm_num) (hn1)
  generalize P.pow (f + g * x) ((k2 : 𝕜) / 2) = X1 at *
  generalize P.pow (d + e * x) n = X2 at *
  generalize I.ln (c * X2) = X3 at *
  generalize P.pow (a + b * X3) ((k1 : 𝕜) / 2) = X4 at *
  generalize eD1 : a + b * X3 = D1 at *
  generalize eD2 : d + e * x = D2 at *
  generalize eD3 : (k2 : 𝕜) / 2 + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads], fun E _ =>
    rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_03Rule010LinearPowerTimesPowerOfLinearInLogOfLinearPowerReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution_holds_complex_integer_exponents : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution_holds_real : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution_holds_real_integer_exponents : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution_holds_complex_integer_exponents : rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution, rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution_holds_real_integer_exponents : rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitution, rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule014LogOfOneOverLinearOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_complex_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_real : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_real_integer_exponents : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_complex_integer_exponents : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_real : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution_holds_real_integer_exponents : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution, rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate]) (by simp)
    rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_real_integer_exponents

