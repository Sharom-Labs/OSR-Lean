module

public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To102
public import OSR.Toolkit.IntegerExponents
public import OSR.Toolkit.Sine
public import OSR.Toolkit.TrigReduction
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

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
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Restrict the source radical to its nonzero chart. All other fields are inherited. -/
def rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy with body :=
      (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) }

theorem rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.body (rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.integrals[0]!).2 (rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[0]! ∈ rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g0
  have g1 := hc _ (show rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[1]! ∈ rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have g2 := hc _ (show rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[2]! ∈ rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g2
  have g3 := hc _ (show rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[3]! ∈ rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2] at pt hF ⊢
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
  let Q := linearInSineValue c d θ
  let T := Real.sqrt Q
  let coordinate' (x : ℝ) := b * Real.cos (e+f*x) * ((Real.sqrt (linearInSineValue c d (e+f*x)))⁻¹*(Real.sqrt (linearInSineValue a b (e+f*x)))⁻¹)
  let U := coordinate' t
  let B := b*c+a*d
  have sn : S≠0 := pt.1.2
  have tn : T≠0 := pt.2.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have hq : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) tn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  have det : b*c-a*d≠0 := g0
  have cd : c^2-d^2≠0 := g2
  obtain ⟨bn,an,Bn,h1,h2,du⟩ := hasDerivAt_cosine_over_two_sqrts_linear_in_sine (e:=e) (f:=f) (t:=t) hab det cd hp hq
  change B≠0 at Bn
  have eqU (x : ℝ) : bTimesCosineOverSqrtOfLinearInSineValue a b (e+f*x)*(Real.sqrt (linearInSineValue c d (e+f*x)))⁻¹=coordinate' x := by
    dsimp only [bTimesCosineOverSqrtOfLinearInSineValue,coordinate']
    ring
  simp only [eqU] at h1 h2 du
  have derivative : HasDerivAt coordinate' (-(f*S*B/(2*b*T^3))) t := du
  let H (u : ℝ) := b+d*u^2
  have idH : H U*T^2=B := h1
  have hn : H U≠0 := fun h => Bn (by rw [← idH,h,zero_mul])
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,⟨⟨hF.1.1,hF.2.1⟩,hF.1.2,hF.2.2⟩,hu,_,derivative,?_⟩
  change P*S⁻¹*T⁻¹ = -(2*b*f⁻¹*(H U)⁻¹*(-(f*S*B/(2*b*T^3))))
  rw [← sq,← idH]
  field_simp [g3,bn,sn,tn,hn]

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:49"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-2)) (.var "a")) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.app2 .mul (.int 2) (.pow (.var "b") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19675
  description := "RUBI 4.1.2.1 #49"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:49" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#49"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.body (rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g0
  have g1 := hc _ (show rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have g2 := hc _ (show rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions[2]! ∈ rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g2
  have g3 := hc _ (show rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions[3]! ∈ rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate.conditions by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate])
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2] at pt hF ⊢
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
  let Q := linearInSineValue c d θ
  let T := Real.sqrt Q
  let coordinate' (x : ℝ) := b * Real.cos (e+f*x) * ((Real.sqrt (linearInSineValue c d (e+f*x)))⁻¹*(Real.sqrt (linearInSineValue a b (e+f*x)))⁻¹)
  let U := coordinate' t
  let B := b*c+a*d
  have sn : S≠0 := pt.2.1
  have tn : T≠0 := pt.2.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have hq : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) tn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  have det : b*c-a*d≠0 := g0
  have cd : c^2-d^2≠0 := g2
  obtain ⟨bn,an,Bn,h1,h2,du⟩ := hasDerivAt_cosine_over_two_sqrts_linear_in_sine (e:=e) (f:=f) (t:=t) hab det cd hp hq
  change B≠0 at Bn
  have eqU (x : ℝ) : bTimesCosineOverSqrtOfLinearInSineValue a b (e+f*x)*(Real.sqrt (linearInSineValue c d (e+f*x)))⁻¹=coordinate' x := by
    dsimp only [bTimesCosineOverSqrtOfLinearInSineValue,coordinate']
    ring
  simp only [eqU] at h1 h2 du
  have derivative : HasDerivAt coordinate' (-(f*S*B/(2*b*T^3))) t := du
  let H (u : ℝ) := 2*b^2+(b*d+ -(a*c))*u^2
  have idH : H U*b*T^2 = a*S^2*B := by
    change (2*b^2-(a*c-b*d)*U^2)*b*T^2 = a*S^2*B at h2
    dsimp only [H]
    linarith only [h2]
  have hn : H U≠0 := by
    intro hz
    rw [hz,zero_mul,zero_mul] at idH
    exact (mul_ne_zero (mul_ne_zero an (pow_ne_zero _ sn)) Bn) idH.symm
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,hF,hu,_,derivative,?_⟩
  change T⁻¹*S⁻¹ = -(2*a*f⁻¹*(H U)⁻¹*(-(f*S*B/(2*b*T^3))))
  field_simp [g3,bn,sn,tn,hn]
  clear * - idH
  grobner

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Restrict the source radical to its nonzero chart. All other fields are inherited. -/
def rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy with body :=
      (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) }

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- `rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate`, stated through its shared definition. -/
def rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate : CalculusRule := rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy

/-- counterexample: The argument of the source square root can vanish at an admissible input where the substitution divides by its square root. Use P/√P in the source to select the punctured domain. -/
theorem rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate_not_holds_real_integer_exponents : ¬rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.Holds .real := by
  show ¬rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy.Holds .real
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  apply Section04_01.not_holds_of_undefined_substitution (env:=(Section04_01.sampleForSubstitutionPole true)) (t:=0) rfl (i:=rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy.integrals[0]!) (g:=rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy.substs[0]!.2)
  · intro k hk
    simp only [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]
    linarith only [Real.sin_le_one (Real.pi/2+v)]
  · simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy]
  · rfl
  · rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]

/-- `rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate`, stated through its shared definition. -/
def rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate : CalculusRule := rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy

/-- counterexample: The source product of roots admits a zero of the radical used in a substitution denominator. Use the punctured source pattern and preserve the replacement. -/
theorem rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate_not_holds_real_integer_exponents : ¬rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate.Holds .real := by
  show ¬rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy.Holds .real
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  apply Section04_01.not_holds_of_undefined_substitution (env:=(Section04_01.sampleForSubstitutionPole true)) (t:=0) rfl (i:=rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy.integrals[0]!) (g:=rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy.substs[0]!.2)
  · intro k hk
    simp only [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]
    linarith only [Real.sin_le_one (Real.pi/2+v)]
  · simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy]
  · rfl
  · rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction with id := rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

def rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate : CalculusRule := { rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction with id := rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.id ++ "Nondegenerate",conditions := [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)), (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)), (.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem Section04_01_02_01.hasDerivAt_real_inv {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

theorem Section04_01_02_01.sine_power_lowering_identity (a b c d f N S C Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:(2*N - 1)≠0) (hsq:Q^2=(a+b*S)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) :
    (((((((-2:ℝ)*d)*(-S*f))*(W*(c+d*S)^1))+((((-2:ℝ)*d)*C)*((N+(-1))*(W*(c+d*S)^0)*(d*(C*f)))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ)))*Q)⁻¹))+(((((-2:ℝ)*d)*C)*(W*(c+d*S)^1))*(-((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))*((1/(2*Q))*(b*(C*f))))*((f*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ)))*Q)⁻¹)^2))) - ((1:ℝ)*((b*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))⁻¹))*((W*(c+d*S)^0)*(Q⁻¹)*((a*c*d)+((-1:ℝ)*b*(((2:ℝ)*(d^2)*(N+((-1:ℝ)*(1:ℝ))))+((c^2)*(((2:ℝ)*N)+((-1:ℝ)*(1:ℝ))))))+(d*((a*d)+((-1:ℝ)*b*c*(((4:ℝ)*N)+((-1:ℝ)*(3:ℝ)))))*S)))=((W*(c+d*S)^2)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i2 : intValue? (env "n"+(-2:ℝ))=some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have i3 : intValue? (env "n"+(-1:ℝ))=some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[0]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have g2 := gs _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g2
  have g3 := gs _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[3]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g3
  have bound : 1 < n := by rw [en] at g3;exact_mod_cast g3
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.body) :
      0<((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) ∧ (n<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*z))≠0) := by
    norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,i3] at hw
    have nonneg : 0≤((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by grind)⟩
  have H := point t source.self_of_nhds
  have hab : env "a"^2=env "b"^2 := by linarith
  have hb : env "b"≠0 := by
    intro b
    have a : env "a"=0 := by rw [b] at hab;simpa using hab
    have h := H.1
    simp [a,b] at h
  have hN : (2*(env "n") - 1)≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,i3] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,i3] at hz ⊢
    grind
  · have slope := slopes _ (show rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i2,i3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := (phase.sin.const_mul (env "d")).const_add (env "c")
    have binD := (phase.sin.const_mul (env "b")).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := Toolkit.hasDerivAt_zpow_succ varD (n+(-2)) (fun h => by dsimp; grind)
    rw [show (n+(-2))+1=n+(-1) by omega] at powD
    have denNZ : ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ)))*(Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := ((((cosD.const_mul ((-2:ℝ)*(env "d"))).mul powD).mul (Section04_01_02_01.hasDerivAt_real_inv (rootD.const_mul ((env "f")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ))))) denNZ))).add ((slope.const_mul ((1:ℝ)*(((env "b")*(((2:ℝ)*(env "n"))+((-1:ℝ)*(1:ℝ))))⁻¹))).neg)
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st3 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) (n+(-2)) (fun h => by grind)
      rw [show (n+(-2))+1=(n+(-1)) by omega] at st3
      have st4 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) (n+(-1)) (fun h => by grind)
      rw [show (n+(-1))+1=n by omega] at st4
      simp only [st4,st3]
      rw [←en]
      generalize hW : (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^(n+(-2)) = W
      have A := Section04_01_02_01.sine_power_lowering_identity (env "a") (env "b") (env "c") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb
      simp only [Real.cot_eq_cos_div_sin,RealFunctions.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1400000

theorem Section04_01_02_01.hasDerivAt_real_inv_duplicate {u:ℝ → ℝ} {j t:ℝ} (h:HasDerivAt u j t) (hn:u t≠0) :
    HasDerivAt (fun z=>(u z)⁻¹) (-j*((u t)⁻¹)^2) t := by
  convert h.inv hn using 1
  ring

theorem Section04_01_02_01.sine_power_raising_identity (a b c d f N S C Q W:ℝ) (hf:f≠0) (hQ:Q≠0) (hN:(N+1)≠0) (hsq:Q^2=(a+b*S)) (circle:S^2+C^2=1) (iso:a^2=b^2) (hb:b≠0) (hcd:c^2-d^2≠0) :
    (((((((-1:ℝ)*d)*(-S*f))*(W*(c+d*S)^1))+((((-1:ℝ)*d)*C)*((N+(1))*(W*(c+d*S)^0)*(d*(C*f)))))*((f*(N+(1:ℝ))*((c^2)+((-1:ℝ)*(d^2)))*Q)⁻¹))+(((((-1:ℝ)*d)*C)*(W*(c+d*S)^1))*(-(((f*(N+(1:ℝ)))*((c^2)+((-1:ℝ)*(d^2))))*((1/(2*Q))*(b*(C*f))))*((f*(N+(1:ℝ))*((c^2)+((-1:ℝ)*(d^2)))*Q)⁻¹)^2))) - ((1:ℝ)*(((2:ℝ)*b*(N+(1:ℝ))*((c^2)+((-1:ℝ)*(d^2))))⁻¹))*((W*(c+d*S)^1)*((a*d)+((-1:ℝ)*(2:ℝ)*b*c*(N+(1:ℝ)))+(b*d*(((2:ℝ)*N)+(3:ℝ))*S))*(Q⁻¹))=((W*(c+d*S)^0)*(Q⁻¹)) := by
  norm_num only [sub_eq_add_neg,Int.reduceNeg,one_mul,mul_one,neg_mul,pow_zero,pow_one] at *
  field_simp [*]
  grobner

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at H
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i5 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have g0 := gs _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[0]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[1]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have g2 := gs _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g2
  have g3 := gs _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.conditions[3]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at g3
  have bound : n < -1 := by rw [en] at g3;exact_mod_cast g3
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have point (z:ℝ) (hw:Defined .real (Function.update env "x" z) rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.body) :
      0<((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) ∧ (n<0 → (env "c"+env "d"*Real.sin (env "e"+env "f"*z))≠0) := by
    norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hw
    have nonneg : 0≤((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z))) := by tauto
    have sq : Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*z)))≠0 := by tauto
    exact ⟨(Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm sq))),(by grind)⟩
  have H := point t source.self_of_nhds
  have hab : env "a"^2=env "b"^2 := by linarith
  have hb : env "b"≠0 := by
    intro b
    have a : env "a"=0 := by rw [b] at hab;simpa using hab
    have h := H.1
    simp [a,b] at h
  have hN : ((env "n")+1)≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hz ⊢
    grind
  · filter_upwards [source] with z hz
    have h := point z hz
    have sq := (Real.sqrt_pos.mpr h.1).ne'
    norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5] at hz ⊢
    grind
  · have slope := slopes _ (show rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.integrals[0]! ∈ rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.integrals by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate])
    norm_num [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate,rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,i5,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ=>env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have cosD := phase.cos
    have varD := (phase.sin.const_mul (env "d")).const_add (env "c")
    have binD := (phase.sin.const_mul (env "b")).const_add (env "a")
    have rootD := (Real.hasDerivAt_sqrt H.1.ne').comp t binD
    have qpos := Real.sqrt_pos.mpr H.1
    have powD := Toolkit.hasDerivAt_zpow_succ varD (n+(0)) (fun h => by dsimp; grind)
    rw [show (n+(0))+1=n+(1) by omega] at powD
    have denNZ : ((env "f")*((env "n")+(1:ℝ))*(((env "c")^2)+((-1:ℝ)*((env "d")^2)))*(Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))))≠0 := by dsimp;norm_num at *; grind
    have D := ((((cosD.const_mul ((-1:ℝ)*(env "d"))).mul powD).mul (Section04_01_02_01.hasDerivAt_real_inv_duplicate (rootD.const_mul (((env "f")*((env "n")+(1:ℝ)))*(((env "c")^2)+((-1:ℝ)*((env "d")^2))))) denNZ))).add ((slope.const_mul ((1:ℝ)*(((2:ℝ)*(env "b")*((env "n")+(1:ℝ))*(((env "c")^2)+((-1:ℝ)*((env "d")^2))))⁻¹))).neg)
    convert D using 1
    all_goals try (funext z; dsimp [Function.comp]; ring)
    all_goals
      try simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,Pi.add_apply] at *
      try simp only [add_zero,zero_add,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_ofNat] at *
      have st5 := Toolkit.zpow_succ_eq_mul (env "c"+env "d"*Real.sin (env "e"+env "f"*t)) n (fun h => by grind)
      simp only [st5]
      rw [←en]
      generalize hW : (env "c"+env "d"*Real.sin (env "e"+env "f"*t))^n = W
      have A := Section04_01_02_01.sine_power_raising_identity (env "a") (env "b") (env "c") (env "d") (env "f") (env "n") (Real.sin (env "e"+env "f"*t)) (Real.cos (env "e"+env "f"*t)) (Real.sqrt ((env "a")+(env "b")*(Real.sin (env "e"+env "f"*t)))) W hf qpos.ne' hN (Real.sq_sqrt H.1.le) (Real.sin_sq_add_cos_sq _) hab hb (by simpa [sub_eq_add_neg] using g2)
      simp only [Real.cot_eq_cos_div_sin,RealFunctions.csc,one_div,div_eq_mul_inv,mul_inv_rev,Function.comp_apply] at *
      convert A.symm using 1 <;> ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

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
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_nine _root_.OSR.Toolkit.intValue_real_eight _root_.OSR.Toolkit.intValue_real_seven _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_five _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_eight _root_.OSR.Toolkit.intValue_real_neg_seven _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_five _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
local macro "source_norm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident, $e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.real, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValues,
    substitutedValueAt, List.lookup, _root_.OSR.RealFunctions.sec, _root_.OSR.RealFunctions.csc, _root_.OSR.RealFunctions.coth, _root_.OSR.RealFunctions.csch, _root_.OSR.RealFunctions.sech, Real.sin_pi_div_six,
    Real.cos_pi_div_six, Real.cos_pi_div_three, Real.sin_pi_div_three, Real.sin_two_mul,
    Real.sqrt_pos, Real.tan_eq_sin_div_cos] )
local macro "on_source" r:ident e:ident : tactic =>
  `(tactic| (source_norm $r:ident $e:ident <;> (repeat' constructor) <;> first | positivity | linarith | nlinarith))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 300000
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "solve_linear" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | positivity | (solve_by_elim (maxDepth := 5) [And.left, And.right]) | (grind (splits := 3)) | ((repeat' rcases ‹_ ∧ _› with ⟨_, _⟩); field_simp [*] <;> first | ring | grobner | grind))

theorem rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.body (rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals[0]!).2 (rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions[0]! ∈ rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions[1]! ∈ rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion])
  have g2 := guards _ (show rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions[2]! ∈ rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion.conditions by simp [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion])
  normalise [rubi04_01_02_01Rule047OneOverProductOfSqrtOfLinearInSinAndLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  have sq0 := Real.sq_sqrt (x := (env "a" + (env "b" * (Real.sin ((env "e" + (env "f" * w)))))))
  solve_linear

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 4))))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 1))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 1),
    .gt (.int (-1)) (.var "n"),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.int (.var "m")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.eq (.var "c") (.int 0)),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.int (.var "m")),
    .or (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.int (.app2 .add (.var "m") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))))) (.eq (.var "c") (.int 0)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int 0)]
  priority := 18622
  description := "RUBI 4.1.2.1 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:29" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#29"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.Holds .real := by
  refine reductionHolds_of_derivative_add_mul_pointwise DerivativeLaws.real rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.body (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.integrals[0]!).2 (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.var "n") (.int 1))) (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((m:ℝ) + (-1*2)) + -1) : ℝ) = some (m - 3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx1 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx2 : intValue? (((m:ℝ) + (-1*2)) : ℝ) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx3 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx4 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx5 : intValue? ((2 + -1) : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx6 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx7 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by ring)
  have idx8 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx9 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx10 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx11 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx12 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  have idx13 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by push_cast; ring)
  norm_num at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  try simp only [sub_eq_add_neg] at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11 idx12 idx13
  have guard0 := hcs (rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.conditions[0]!) (by simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard0
  have guard1 := hcs (rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.conditions[1]!) (by simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard1
  have guard2 := hcs (rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.conditions[2]!) (by simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard2
  have guard3 := hcs (rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.conditions[3]!) (by simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard3
  have bound3 : 1 < m := by exact_mod_cast guard3
  have guard4 := hcs (rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.conditions[4]!) (by simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard4
  have bound4 : n < -1 := by exact_mod_cast guard4
  have guard9 := hcs (rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.conditions[9]!) (by simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate])
  norm_num [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at guard9
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11, idx12, idx13]
  all_goals try solve | grind -ring (splits := 5)
  have dom1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by grind -ring
  have power1_1 : (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^(n + (1)) = (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n * (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t))))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "c" + (env "d" * (Real.sin (env "e" + (env "f" * t)))))^n = W1
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  have haCases : env "a" = env "b" ∨ env "a" = -env "b" := by
    have hz : (env "a"-env "b")*(env "a"+env "b")=0 := by linear_combination guard1
    rcases mul_eq_zero.mp hz with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  have hC : C^2 = 1-S^2 := by linarith only [circle]
  by_cases hm2 : m=2
  · subst m
    norm_num
    field_simp [*]
    rcases haCases with ha | ha
    all_goals rw [ha]
    all_goals (ring_nf; rw [hC]; ring)
  · have dom0 : (env "a"+env "b"*S) ≠ 0 ∨ 0 ≤ m + -3 := Or.inr (by omega)
    have h1 := zpow_add_int (env "a"+env "b"*S) (m + -3) 1 dom0
    have h3 := zpow_add_int (env "a"+env "b"*S) (m + -3) 3 dom0
    rw [show m + -3 + (1:ℕ) = m + -2 by omega] at h1
    rw [show m + -3 + (3:ℕ) = m by omega] at h3
    rw [h1,h3]
    generalize (env "a"+env "b"*S)^(m + -3)=W0
    field_simp [*]
    rcases haCases with ha | ha
    all_goals rw [ha]
    all_goals (ring_nf; rw [hC]; ring)

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "d")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.var "b") (.app2 .add (.pow (.var "d") (.int 2)) (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.var "m") (.int 1)))))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.int 2))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0)]
  priority := 12876
  description := "RUBI 4.1.2.1 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:27" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#27"

/-- integration.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:50"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))) (.app2 .add (.app2 .add (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "c")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .add (.var "m") (.var "n")))) (.app2 .mul (.app2 .mul (.var "d") (.app2 .add (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "m")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1)))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.var "n") (.int 1),
    .int (.var "n"),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int 0)]
  priority := 12738
  description := "RUBI 4.1.2.1 #50"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:50" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#50"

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

theorem rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.conditions rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.body
    rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hafm :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2)
    (.var "m")) (.int 1))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hafm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hafm
  have h2m : 2 * env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hafm
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, sub_eq_add_neg] using h
  have hb : env "b" ≠ 0 := by
    intro h0
    have : env "a" ^ 2 = 0 := by rw [h0] at hab; linear_combination hab
    exact ha ((pow_eq_zero_iff two_ne_zero).1 this)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hmneg : m < 0 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate])
    have h' : env "m" < 0 := by
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    exact_mod_cast h'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, ha, hb, hf, h2m] at h ⊢
    tauto
  · simp only [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m +
        1) * (env "a" * env "c" * env "d" * (env "m" - 1) + env "b" *
        (env "d" ^ 2 + env "c" ^ 2 * (env "m" + 1)) + env "d" *
        (env "a" * env "d" * (env "m" - 1) + env "b" * env "c" * (env "m" + 2)) *
        Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em1, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.result) = fun w => (env "b" * env "c" - env "a" * env "d") *
            Real.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Real.sin (env "e" + env "f" * w)) ^ m *
            (env "c" + env "d" * Real.sin (env "e" + env "f" * w)) *
            (env "a" * env "f" * (2 * env "m" + 1))⁻¹ + (env "a" * env "b" * (2 * env "m" + 1))⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ 2 := by
      simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hAne : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 :=
        hD t hF.self_of_nhds hmneg
    have hS := (Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow m _ (Or.inl hAne)) hA
    have hCl := (hS.const_mul (env "d")).const_add (env "c")
    refine (((((hCd.const_mul _).mul hAp).mul hCl).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m - 1) 1 (Or.inl hAne)
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) (m - 1) 2 (Or.inl hAne)
      rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
    rw [eA2, eA]
    have h2mc : 2 * ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact h2m
    have h2mc' : ((m : ℤ) : ℝ) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact h2mc
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m - 1) = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "a"^2*env "b"*env "d"^2*P -
        env "a"*env "b"^2*env "c"*env "d"*P*((m : ℤ) : ℝ) + env "a"*env "b"^2*env "c"*env "d"*P -
        env "a"*env "b"^2*env "d"^2*P*S*((m : ℤ) : ℝ) - env "a"*env "b"^2*env "d"^2*P*S +
        env "b"^3*env "c"^2*P*((m : ℤ) : ℝ) + env "b"^3*env "c"*env "d"*P*S*((m : ℤ) : ℝ) +
        env "b"^3*env "c"*env "d"*P*S) * hP +
        (env "a"*env "c"*env "d"*P*((m : ℤ) : ℝ) - env "a"*env "c"*env "d"*P +
        env "a"*env "d"^2*P*S*((m : ℤ) : ℝ) - env "a"*env "d"^2*P*S -
        env "b"*env "c"^2*P*((m : ℤ) : ℝ) - env "b"*env "c"*env "d"*P*S*((m : ℤ) : ℝ) -
        env "b"*env "c"*env "d"*P*S - env "b"*env "d"^2*P*S^2) * hab

theorem rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.conditions rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.body
    rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hafm :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2)
    (.var "m")) (.int 1))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate])
  have ha : env "a" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hafm
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hafm
  have h2m : 2 * env "m" + 1 ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hafm
  have hab : env "a" ^ 2 - env "b" ^ 2 = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b")
      (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, sub_eq_add_neg] using h
  have hb : env "b" ≠ 0 := by
    intro h0
    have : env "a" ^ 2 = 0 := by rw [h0] at hab; linear_combination hab
    exact ha ((pow_eq_zero_iff two_ne_zero).1 this)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hmneg : m < 0 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex] at h
    have h' := h.2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at h'
    have h'' : (m : ℝ) < 0 := by
      norm_num at h'
      linarith
    exact_mod_cast h''
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one, ha, hb, hf,
        h2m] at h ⊢
    tauto
  · simp only [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" *
        Complex.sin (env "e" + env "f" * t)) ^ (m + 1) *
        (env "a" * env "c" * env "d" * (env "m" - 1) + env "b" *
        (env "d" ^ 2 + env "c" ^ 2 * (env "m" + 1)) + env "d" *
        (env "a" * env "d" * (env "m" - 1) + env "b" * env "c" * (env "m" + 2)) *
        Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, em1, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.result) = fun w => (env "b" * env "c" - env "a" * env "d") *
            Complex.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Complex.sin (env "e" + env "f" * w)) ^ m *
            (env "c" + env "d" * Complex.sin (env "e" + env "f" * w)) *
            (env "a" * env "f" * (2 * env "m" + 1))⁻¹ + (env "a" * env "b" * (2 * env "m" + 1))⁻¹ *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
      try ring
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ 2 := by
      simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hAne : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 :=
        hD t hF.self_of_nhds hmneg
    have hS := (Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow m _ (Or.inl hAne)) hA
    have hCl := (hS.const_mul (env "d")).const_add (env "c")
    refine (((((hCd.const_mul _).mul hAp).mul hCl).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.mul_apply]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 1 (Or.inl hAne)
      rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ 2 := by
      have := zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) (m -
          1) 2 (Or.inl hAne)
      rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
    rw [eA2, eA]
    have h2mc : 2 * ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact h2m
    have h2mc' : ((m : ℤ) : ℂ) * 2 + 1 ≠ 0 := by rw [mul_comm]; exact h2mc
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m - 1) = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "a"^2*env "b"*env "d"^2*P -
        env "a"*env "b"^2*env "c"*env "d"*P*((m : ℤ) : ℂ) + env "a"*env "b"^2*env "c"*env "d"*P -
        env "a"*env "b"^2*env "d"^2*P*S*((m : ℤ) : ℂ) - env "a"*env "b"^2*env "d"^2*P*S +
        env "b"^3*env "c"^2*P*((m : ℤ) : ℂ) + env "b"^3*env "c"*env "d"*P*S*((m : ℤ) : ℂ) +
        env "b"^3*env "c"*env "d"*P*S) * hP +
        (env "a"*env "c"*env "d"*P*((m : ℤ) : ℂ) - env "a"*env "c"*env "d"*P +
        env "a"*env "d"^2*P*S*((m : ℤ) : ℂ) - env "a"*env "d"^2*P*S -
        env "b"*env "c"^2*P*((m : ℤ) : ℂ) - env "b"*env "c"*env "d"*P*S*((m : ℤ) : ℂ) -
        env "b"*env "c"*env "d"*P*S - env "b"*env "d"^2*P*S^2) * hab

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.conditions rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.body
    rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real,
        Toolkit.intValue_real_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hn5_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : env "m" + env "n" ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h
  have hb3 : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
    have h' : (1 : ℝ) < ((k : ℤ) : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkk]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
  have hlek1 : k ≤ 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, emmk2, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emmk1,
        Toolkit.intValue_real_neg_one] at h hn0 hn2 hn5_0 hn5_1 hda hdb ⊢
    try tauto
  · simp only [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2)) *
        (((env "d" *
        (((env "a" * env "c") * env "m") + ((env "b" * env "d") * (env "n" + (-1))))) +
        ((env "b" * (env "c") ^ 2) * (env "m" + env "n"))) +
        ((env "d" *
        (((env "a" * env "d") * env "m") +
        ((env "b" * env "c") * ((env "m" + (2 * env "n")) + (-1))))) *
        Real.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, emmk2, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.result) =
            fun w => ((((((-1) * env "d") * Real.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * w)))))) ^ (k - 1)) *
            ((env "f" * (env "m" + env "n")))⁻¹) + (1 * ((env "b" * (env "m" + env "n")))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, emmk1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.body =
        ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k) := by
      simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "d"))).mul ((Real.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ (hdzk (k - 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Real.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * (env "m" + env "n")))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, show k - 1 - 1 = k - 2 by ring]
    have hn5_1c : ((m : ℤ) : ℝ) + ((k : ℤ) : ℝ) ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 2 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have el1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              2) 1 hdmk
          rwa [show k - 2 + ((1 : ℕ) : ℤ) = k - 1 by push_cast; ring] at this
        have el2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              2) 2 hdmk
          rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
        have el3k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              2) 3 hdmk
          rwa [show k - 2 + ((3 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have el4k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 4 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              2) 4 hdmk
          rwa [show k - 2 + ((4 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [el1k, el2k]
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "d"^2*Pk*((k : ℤ) : ℝ) + env "d"^2*Pk) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · have hdmm : (env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m - 1 :=
          by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k - 2 :=
            by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have el1k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              2) 1 hdmk
          rwa [show k - 2 + ((1 : ℕ) : ℤ) = k - 1 by push_cast; ring] at this
        have el2k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              2) 2 hdmk
          rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
        have el3k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              2) 3 hdmk
          rwa [show k - 2 + ((3 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have el4k : ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ 4 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) (k -
              2) 4 hdmk
          rwa [show k - 2 + ((4 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [el1k, el2k]
        generalize ((env "a" + (env "b" * Real.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Real.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) = Pk
        generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "a"*env "b"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℝ) +
            env "a"*env "b"*env "d"^2*env "f"*Pk*Pm -
            env "b"^2*env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) -
            env "b"^2*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℝ) -
            env "b"^2*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ) +
            env "b"^2*env "d"^2*env "f"*Pk*Pm*S) * hP +
            (env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℝ) +
            env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℝ)) * hr1

set_option maxHeartbeats 1000000 in
theorem rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.conditions rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.body
    rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.integrals
  intro env hc t hF
  have hn0 : (env "b" * env "c") + (((-1) * env "a") * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hn0v : (env "b" * env "c") + (-env "a" * env "d") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hr1 : (env "a") ^ 2 + ((-1) * (env "b") ^ 2) - (0) = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  have hn2 : (env "c") ^ 2 + ((-1) * (env "d") ^ 2) ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hn2v : (env "c") ^ 2 + -(env "d") ^ 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex,
        Toolkit.intValue_complex_two] using hc (.ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hc5 :=
      hc (.ne (.app2 .mul (.var "f") (.app2 .add (.var "m") (.var "n"))) (.int 0)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
  have hn5_0 : env "f" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc5
  have hn5_1 : env "m" + env "n" ≠ 0 := by
    have h := hc5
    simp [Condition.Holds, Defined, eval] at h
    tauto
  have hda : env "a" ≠ 0 := by
    intro hza
    have hzb : env "b" = 0 := by
      have h2 : env "b" ^ 2 = 0 := by linear_combination (-1) * hr1 - (-env "a") * hza
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (-env "d") * hza + (env "c") * hzb)
  have hdb : env "b" ≠ 0 := by
    intro hzb
    have hza : env "a" = 0 := by
      have h2 : env "a" ^ 2 = 0 := by linear_combination (1) * hr1 - (-env "b") * hzb
      exact pow_eq_zero_iff (by norm_num) |>.1 h2
    exact hn0 (by linear_combination (env "c") * hzb + (-env "d") * hza)
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm] at h
  rcases hkk : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h
  have hb3 : 1 < k := by
    have h := hc (.gt (.var "n") (.int 1)) (by simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkk, Complex.ext_iff] at h
    have h' : (1 : ℝ) < ((k : ℤ) : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltk : k < 1 → k < 0 := by omega
  have hlek1 : k ≤ 1 → k < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "n" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "n" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "n" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.body →
      (m < 0 → (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) ∧
          (k < 0 → (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w))))) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, emmk2, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emmk1,
        Toolkit.intValue_complex_neg_one] at h hn0 hn2 hn5_0 hn5_1 hda hdb ⊢
    try tauto
  · simp only [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "a" +
        (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2)) *
        (((env "d" *
        (((env "a" * env "c") * env "m") + ((env "b" * env "d") * (env "n" + (-1))))) +
        ((env "b" * (env "c") ^ 2) * (env "m" + env "n"))) +
        ((env "d" *
        (((env "a" * env "d") * env "m") +
        ((env "b" * env "c") * ((env "m" + (2 * env "n")) + (-1))))) *
        Complex.sin ((env "e" + (env "f" * t)))))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, emmk2, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.result) =
            fun w => ((((((-1) * env "d") * Complex.cos ((env "e" + (env "f" * w)))) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (m)) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * w)))))) ^ (k - 1)) *
            ((env "f" * (env "m" + env "n")))⁻¹) + (1 * ((env "b" * (env "m" + env "n")))⁻¹) *
            Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hkm, emmk1, Toolkit.intValue_complex_neg_one,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.body =
        ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m) *
        ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k) := by
      simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) →
        (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((((hasDerivAt_const t (((-1) *
        env "d"))).mul ((Complex.hasDerivAt_cos _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (m) _ (hdzm (m) (by omega))) ((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k - 1) _ (hdzk (k - 1) (by omega))) ((hasDerivAt_const t (env "c")).add ((hasDerivAt_const t (env "d")).mul ((Complex.hasDerivAt_sin _).comp t ((hasDerivAt_const t (env "e")).add ((hasDerivAt_const t (env "f")).mul (hasDerivAt_id' t)))))))).mul (hasDerivAt_const t (((env "f" * (env "m" + env "n")))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, show k - 1 - 1 = k - 2 by ring]
    have hn5_1c : ((m : ℤ) : ℂ) + ((k : ℤ) : ℂ) ≠ 0 :=
        by rw [← (intValue?_eq_some_iff _ _).1 hkm, ← (intValue?_eq_some_iff _ _).1 hkk]; exact hn5_1
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · subst hm0
        simp only [zero_add, zero_sub, zpow_zero, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            2 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have el1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              2) 1 hdmk
          rwa [show k - 2 + ((1 : ℕ) : ℤ) = k - 1 by push_cast; ring] at this
        have el2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              2) 2 hdmk
          rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
        have el3k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              2) 3 hdmk
          rwa [show k - 2 + ((3 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have el4k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 4 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              2) 4 hdmk
          rwa [show k - 2 + ((4 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [el1k, el2k]
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        have hden : ((k : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
        rw [div_eq_iff hden]
        linear_combination (-env "d"^2*Pk*((k : ℤ) : ℂ) + env "d"^2*Pk) * hP + (0) * hr1
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        exact absurd hb3 (by omega)
      · have hdmm : (env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ m -
          1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ m =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 1) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m + 2) =
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) *
            ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) (m -
              1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m]
        have hdmk : (env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ k -
            2 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have el1k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              2) 1 hdmk
          rwa [show k - 2 + ((1 : ℕ) : ℤ) = k - 1 by push_cast; ring] at this
        have el2k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              2) 2 hdmk
          rwa [show k - 2 + ((2 : ℕ) : ℤ) = k by push_cast; ring] at this
        have el3k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 1) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              2) 3 hdmk
          rwa [show k - 2 + ((3 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have el4k : ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k + 2) =
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) *
            ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ 4 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) (k -
              2) 4 hdmk
          rwa [show k - 2 + ((4 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [el1k, el2k]
        generalize ((env "a" + (env "b" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (m - 1) = Pm
        generalize ((env "c" + (env "d" * Complex.sin ((env "e" + (env "f" * t)))))) ^ (k - 2) = Pk
        generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
        generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
        field_simp
        linear_combination (-env "a"*env "b"*env "d"^2*env "f"*Pk*Pm*((k : ℤ) : ℂ) +
            env "a"*env "b"*env "d"^2*env "f"*Pk*Pm -
            env "b"^2*env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) -
            env "b"^2*env "d"^2*env "f"*Pk*Pm*S*((k : ℤ) : ℂ) -
            env "b"^2*env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ) +
            env "b"^2*env "d"^2*env "f"*Pk*Pm*S) * hP +
            (env "c"*env "d"*env "f"*Pk*Pm*((m : ℤ) : ℂ) +
            env "d"^2*env "f"*Pk*Pm*S*((m : ℤ) : ℂ)) * hr1

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #26: rewriting as another integral. -/
theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.conditions
      rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body
      rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((hc.mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hb1p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body
    rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  have hf : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  have hm2 : env "m" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, hb, hf, hm2] at h ⊢
    tauto
  · simp only [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "b" * (env "m" + 1) - env "a" * Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result) = fun w => -1 * Real.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Real.sin (env "e" + env "f" * w)) ^ (m + 1) *
            (env "b" * env "f" * (env "m" + 2))⁻¹ + (env "b" * (env "m" + 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body =
        (Real.sin (env "e" + env "f" * t)) ^ 2 *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m := by
      simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm2c : ((m : ℤ) : ℝ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "b"*P*((m : ℤ) : ℝ) - env "b"*P) * hP

theorem rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction_holds_complex_integer_exponents : rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.conditions rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body
    rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  have hf : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  have hm2 : env "m" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, hb, hf, hm2] at h ⊢
    tauto
  · simp only [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "b" * (env "m" + 1) - env "a" * Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, sub_eq_add_neg, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.result) = fun w => -1 * Complex.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Complex.sin (env "e" + env "f" * w)) ^ (m + 1) *
            (env "b" * env "f" * (env "m" + 2))⁻¹ + (env "b" * (env "m" + 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction.body =
        (Complex.sin (env "e" + env "f" * t)) ^ 2 *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m := by
      simp [rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm2c : ((m : ℤ) : ℂ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "b"*P*((m : ℤ) : ℂ) - env "b"*P) * hP

/-- 4.1.2.1 #27: raising `m` by 1. -/
theorem rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.body
      rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, he1, -, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul ((hs.const_mul _).const_add _)).mul_const
    _).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : 2 * m + 1 = w2 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hg1 hb10
    grind
  · field_simp
    subst hw1 hw2 hz1
    clear hn1 hn2 hn3 hn4 hg1 hb10
    grind

theorem rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.1 #28: rewriting as another integral. -/
theorem rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.conditions
      rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.body
      rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.result rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 2 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  grind

theorem rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.conditions rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.body
    rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.result rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
  have hf : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
  have hm2 : env "m" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.body →
      (m < 0 → env "a" + env "b" * Real.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hf,
        hm2] at h ⊢
    tauto
  · simp only [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "b" * (env "d" ^ 2 * (env "m" + 1) + env "c" ^ 2 * (env "m" + 2)) - env "d" *
        (env "a" * env "d" - 2 * env "b" * env "c" * (env "m" + 2)) *
        Real.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.result) = fun w => -(env "d" ^ 2) *
            Real.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Real.sin (env "e" + env "f" * w)) ^ (m + 1) *
            (env "b" * env "f" * (env "m" + 2))⁻¹ + (env "b" * (env "m" + 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, em1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.body =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Real.sin (env "e" + env "f" * t)) ^ 2 := by
      simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Real.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Real.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Real.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm2c : ((m : ℤ) : ℝ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Real.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Real.sin (env "e" + env "f" * t)) ^ m = P
    generalize Real.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Real.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "b"*env "d"^2*P*((m : ℤ) : ℝ) - env "b"*env "d"^2*P) * hP

theorem rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_complex_integer_exponents : rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.conditions rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.body
    rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.result rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.integrals
  intro env hc t hF
  have hb : env "b" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "b") (.int 0)) (by simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
  have hf : env "f" ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
  have hm2 : env "m" + 2 ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, Toolkit.intValue_complex_neg_one] using hc (.ne (.app2 .add (.var "m") (.int 2)) (.int 0)) (by simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h
  have em1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hm1 : m + 1 < 0 → m < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.body →
      (m < 0 → env "a" + env "b" * Complex.sin (env "e" + env "f" * w) ≠ 0) := by
    intro w h
    simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two] at h ⊢
    tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, hb, hf,
        hm2] at h ⊢
    tauto
  · simp only [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "b" * (env "d" ^ 2 * (env "m" + 1) + env "c" ^ 2 * (env "m" + 2)) - env "d" *
        (env "a" * env "d" - 2 * env "b" * env "c" * (env "m" + 2)) *
        Complex.sin (env "e" + env "f" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, sub_eq_add_neg, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.integrals.map (·.1)) Φ
        "x" w) rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.result) = fun w => -(env "d" ^ 2) *
            Complex.cos (env "e" + env "f" * w) *
            (env "a" + env "b" * Complex.sin (env "e" + env "f" * w)) ^ (m + 1) *
            (env "b" * env "f" * (env "m" + 2))⁻¹ + (env "b" * (env "m" + 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, em1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction.body =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "c" + env "d" * Complex.sin (env "e" + env "f" * t)) ^ 2 := by
      simp [rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two]
    rw [hfun, hEF]
    have hA0 := hD t hF.self_of_nhds
    have hS := (Complex.hasDerivAt_sin _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hCd := (Complex.hasDerivAt_cos _).comp t (Toolkit.hasDerivAt_const_add_mul_variable (env "e") (env "f") t)
    have hA := (hS.const_mul (env "b")).const_add (env "a")
    have hdisj : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m := by
      by_cases hk : m < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hdisj1 : env "a" + env "b" * Complex.sin (env "e" + env "f" * t) ≠ 0 ∨ 0 ≤ m + 1 :=
        hdisj.imp id (fun h => by omega)
    have hAp := HasDerivAt.comp t (hasDerivAt_zpow (m + 1) _ hdisj1) hA
    refine ((((hCd.const_mul _).mul hAp).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have eA : (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ (m + 1) =
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m *
        (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) := by
      have := Toolkit.zpow_add_natCast_of_ne_zero_or_nonneg (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) m 1 hdisj
      rwa [pow_one] at this
    rw [eA]
    have hm2c : ((m : ℤ) : ℂ) + 2 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hm2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    push_cast
    have hP := Complex.sin_sq_add_cos_sq (env "e" + env "f" * t)
    generalize (env "a" + env "b" * Complex.sin (env "e" + env "f" * t)) ^ m = P
    generalize Complex.sin (env "e" + env "f" * t) = S at hP ⊢
    generalize Complex.cos (env "e" + env "f" * t) = C at hP ⊢
    field_simp
    linear_combination (-env "b"*env "d"^2*P*((m : ℤ) : ℂ) - env "b"*env "d"^2*P) * hP

/-- 4.1.2.1 #29: lowering `m` by 2 and raising `n` by 1. -/
theorem rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.body
      rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, -, -, -, -, ⟨⟨hn3, hn4⟩, hn5⟩, hn6⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1n.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : n + 1 = w3 at *
  generalize hw4 : b * c + a * d = w4 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hw4 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hw4 hz1 hz2
    clear hn1 hn2 hn3 hn4 hn5 hn6 hb10 hb20
    grind

theorem rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule029TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.1 #30: lowering `m` by 2. -/
theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.conditions
      rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.body
      rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn3, hn4, hn5, he1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1n.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2p.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2
  grind

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

/-- 4.1.2.1 #45: lowering `n` by 2. -/
theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.body
      rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hz, hcd, hl, -, hf⟩ := hcs
  obtain ⟨hb1, hr, hr0⟩ := hF
  have hl := ord.1 _ hl
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 :=
    hr0.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_neg_one h
  have hb1q := hb1.mono fun x h => K.defined_add_neg_two h
  have hn1 : ¬2 * n + -1 = 0 := hl.2.2
  have hg : ∀ᶠ x in 𝓝 t, (¬f = 0 ∧ ¬2 * n + -1 = 0) ∧ ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∨
      P.powDefined (f * (2 * n + -1) * I.root (a + b * I.sin (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hRt := hRd.comp t ((hs.const_mul b).const_add a)
  have hden : f * (2 * n + -1) * I.root (a + b * I.sin (e + f * t)) 2 ≠ 0 := by
    have h1 := hg.self_of_nhds
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_neg_two _ hb10, K.pow_add_neg_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.root (a + b * I.sin (e + f * t)) 2 = R at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear hden hg hRd hRt trig
  generalize hz1 : c + d * sn = z1 at *
  generalize hw1 : 2 * n + -1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hz1 hw1
    grind
  · field_simp
    subst hz1 hw1
    grind

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_root_sq_eq_and_hasDerivAt

theorem rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_root_sq_eq_and_hasDerivAt

/-- 4.1.2.1 #46: raising `n` by 1. -/
theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (root : ∀ u, I.rootDefined u 2 → I.root u 2 ≠ 0 → I.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => I.root w 2) ((2 * I.root u 2)⁻¹) u) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.body
      rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨he, hz, hcd, hl, -, hf⟩ := hcs
  obtain ⟨hb1, hr, hr0⟩ := hF
  have hl := ord.2 _ hl
  have hr1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 :=
    hr0.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  obtain ⟨hR, hRd⟩ := root _ hr.self_of_nhds hr1.self_of_nhds
  have hR0 := hr1.self_of_nhds
  have hb : ¬b = 0 := by
    rintro rfl
    have ha : a = 0 := by simpa using hz
    exact pow_ne_zero 2 hR0 (by rw [hR]; simp [ha])
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hb1q := hb1.mono fun x h => K.defined_add_neg_two h
  have hn1 : ¬n + 1 = 0 := hl.2.1
  have hg : ∀ᶠ x in 𝓝 t, ((¬f = 0 ∧ ¬n + 1 = 0) ∧ ¬c ^ 2 + -d ^ 2 = 0) ∧
      ¬I.root (a + b * I.sin (e + f * x)) 2 = 0 ∨
      P.powDefined (f * (n + 1) * (c ^ 2 + -d ^ 2) * I.root (a + b * I.sin (e + f * x)) 2) (-1) :=
    hr1.mono fun x h => Or.inl (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hRt := hRd.comp t ((hs.const_mul b).const_add a)
  have hden : f * (n + 1) * (c ^ 2 + -d ^ 2) * I.root (a + b * I.sin (e + f * t)) 2 ≠ 0 := by
    have h1 := hg.self_of_nhds
    simp only [ne_eq, mul_eq_zero, not_or]
    tauto
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul
      ((hRt.const_mul _).fun_inv hden)).neg.add (h1.const_mul _).neg).congr_deriv ?_
  simp only [Pi.mul_apply, Function.comp_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (c + d * I.sin (e + f * t)) n = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.root (a + b * I.sin (e + f * t)) 2 = R at *
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear hden hg hRd hRt trig
  generalize hz1 : c + d * sn = z1 at *
  generalize hw1 : n + 1 = w1 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 hz)
  · field_simp
    subst hz1 hw1
    grind
  · field_simp
    subst hz1 hw1
    grind

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_root_sq_eq_and_hasDerivAt

theorem rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one
    Toolkit.complex_root_sq_eq_and_hasDerivAt

/-- 4.1.2.1 #50: lowering `n` by 2. -/
theorem rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.body
      rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.result rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, he1, hn2, -, -, hn3, hn4⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬b = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * I.sin (e + f * v)) hb2m.self_of_nhds
    ((hs.const_mul _).const_add _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.sin (e + f * t)) m = U
  generalize P.pow (c + d * I.sin (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  generalize hz2 : c + d * sn = z2 at *
  clear trig
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : c ^ 2 + -d ^ 2 = w2 at *
  generalize hw3 : m + n = w3 at *
  obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind
  · field_simp
    subst hw1 hw2 hw3 hz1 hz2
    clear hn1 hn2 hn3 hn4 hg1 hb10 hb20
    grind

theorem rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_02_01Rule050TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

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

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution.heads rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    refine ⟨hf₀, fun σ => env "a" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.add_mul_sin_pos_of_nonneg
      hc hsc ha₀ hq hF.1
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    rw [s₀]
    refine ⟨fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "f"), t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · skip
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      have t₅ := t₁.ne'
      have t₆ := t₂.ne'
      field_simp
      linear_combination T * t - (T * env "a" * A) * s₂⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, Hg1, Ho2, -, -, -, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨hp3.1, hp4.1⟩, ⟨⟨⟨H8, H9⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b * (a * d * n + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x))) / (a * (2 * m + 1) * (a + b * I.sin
      (e + f * x)) * (c + d * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (a * d * n + b * c * m + b * d * m * I.sin (e + f * x) + b * d * n * I.sin
      (e + f * x)))) / (a * b * (2 * m + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin
      (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_01Rule031TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, Ho2, -, -, -, -, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.sin
      (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * f * (2 * m + 1) ≠ 0 := by
    rw [show a * f * (2 * m + 1) = a * f * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H5)) (hn1)
  have hn3 : a * b * (2 * m + 1) ≠ 0 := by
    rw [show a * b * (2 * m + 1) = a * b * (2 * m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H4)) (hn1)
  refine ⟨⟨hp4.1, hp5.1⟩, ⟨⟨⟨H7, hp1.1⟩, hn2⟩, hn3⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (a * d - b * c) * (a * d * n - a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x)))) / (a *
      (2 * m + 1) * (a + b * I.sin (e + f * x)) * (c + d * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (a * d * m - a * d * n + a * d - b * c * m - b * d * n * I.sin
      (e + f * x) + b * d * I.sin (e + f * x))) / (a * b * (2 * m + 1) * (a + b * I.sin
      (e + f * x)) * (c + d * I.sin (e + f * x)))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn4 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  generalize eD3 : 2 * m + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_01Rule032TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, -, -, -, -, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + -1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := m + 1) (r := P.pow (a + b * I.sin
      (e + f * x)) m * (a + b * I.sin (e + f * x))) 1 1 H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : 2 * m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : a * f * (2 * m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * f * (2 * m + 1) * (b * c + -1 * a * d) = (-1) * (2 * m + 1) * a * f *
        (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (H5)) (hn2)
  have hn4 : a * (2 * m + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * (2 * m + 1) * (b * c + -1 * a * d) = (-1) * (2 * m + 1) * a *
        (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨hp4.1, H9⟩, ⟨⟨⟨H8, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * b ^ 2 * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x)))) / (a *
      (2 * m + 1) * (a + b * I.sin (e + f * x)) * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) m * P.pow (c + d * I.sin
      (e + f * x)) n * (a * d * n + a * d + b * c * m + b * d * m * I.sin
      (e + f * x) + b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x))) / (a *
      (2 * m + 1) * (a + b * I.sin (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  have hn5 : 2 * m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * m + 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_01Rule033TwoPowersOfLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction.conditions rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction.body rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction.result rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, Ho1, -, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.sin
      (e + f * x)) n * ((c + d * I.sin (e + f * x)) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨hp3.1, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (H5) (H4)) (H8)⟩, mul_ne_zero (H5) (H6)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n * (a * d - b * c) *
      (a * d * n - a * d - b * c + b * d * n * I.sin (e + f * x) - 2 * b * d * I.sin
      (e + f * x))) / (a * (a + b * I.sin (e + f * x)) ^ 2 * (c + d * I.sin (e + f * x)) ^ 2))
      (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n *
      (a * d * n - b * c + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x))) / (a * b *
      (c + d * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction_holds_real : rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction_holds_complex : rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_01Rule034PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction.conditions rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction.body rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction.result rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, Ho1, -, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H7 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨H7, ⟨⟨hp1.1, mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H4)) (H1)) (H8)⟩, mul_ne_zero
      (H5) (H1)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n * b ^ 2 *
      (a * d * n + a * d - b * c + b * d * n * I.sin (e + f * x))) / (a * (a + b * I.sin
      (e + f * x)) ^ 2 * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n *
      (a * d * n + a * d - b * c + b * d * n * I.sin (e + f * x)))) / (a * (a + b * I.sin
      (e + f * x)) ^ 2 * (a * d - b * c))) hq1 ?_
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction_holds_real : rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction_holds_complex : rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_01Rule035PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.conditions rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.body rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.result rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env "a" = a,
      env "b" = b at *
  obtain ⟨H1, hq1, H2, -, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  refine ⟨hp2.1, ⟨⟨H8, mul_ne_zero (mul_ne_zero (H6) (H4)) (H9)⟩, mul_ne_zero (H6) (H7)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n * b *
      (a * d * n - b * c + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x)))) / (a *
      (c + d * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) ^ 2)) (L.fn.cos_sq_eq
      (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n *
      (a * d * n - b * c + b * d * n * I.sin (e + f * x) - b * d * I.sin (e + f * x))) / (a * b *
      (c + d * I.sin (e + f * x)) * (a + b * I.sin (e + f * x)) ^ 2)) hq1 ?_
  have hx1 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.cos (e + f * x) = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_real : rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_complex : rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction.HoldsForAllExponents .complex := rubi04_01_02_01Rule036PowerOfLinearInSinOverLinearInSinReduction_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.body)
      rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨H1, hq1, H2, Hg1, ⟨k1, hi1⟩, H3, H4, H5, H6⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H7, H8, H9⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1 * 1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (c + d * I.sin (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : f * (2 * ((k1 : 𝕜) / 2) + 1) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show f * (2 * ((k1 : 𝕜) / 2) + 1) * I.root (a + b * I.sin (e + f * x)) 2 = f * I.root
        (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (H5) ((L.root_ne_zero H8 H7))) (hn1)
  have hn3 : b * (2 * ((k1 : 𝕜) / 2) + 1) ≠ 0 := by
    rw [show b * (2 * ((k1 : 𝕜) / 2) + 1) = b * ((k1 : 𝕜) + 1) by (field_simp <;> ring)]
    exact mul_ne_zero (H4) (hn1)
  refine ⟨⟨H8, hp2.1⟩, ⟨⟨⟨H9, H8, hn2⟩, hn3⟩, fun _ => H7⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * b * (a * d *
      (k1 : 𝕜) - b * c + b * d * I.sin (e + f * x) * (k1 : 𝕜) - b * d * I.sin (e + f * x)))) /
      (I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 1) * (a + b * I.sin (e + f * x)) *
      (c + d * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a * d *
      (k1 : 𝕜) - b * c - b * d * I.sin (e + f * x) * (k1 : 𝕜) - b * d * I.sin (e + f * x))) /
      (b * I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 1) * (c + d * I.sin
      (e + f * x)))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a * d *
      (k1 : 𝕜) - b * c + b * d * I.sin (e + f * x) * (k1 : 𝕜) - b * d * I.sin (e + f * x))) /
      (b * I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 1) * (a + b * I.sin (e + f * x)) *
      (c + d * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H7)
  have hx2 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) / 2) + 1 by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : 2 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))⟩,
    ((rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))⟩,
    ((rubi04_01_02_01Rule037SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.body)
      rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, H3, ⟨k1, hi1⟩, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : c - d ≠ 0 := fun h => H2 (by linear_combination (c + d) * h)
  have hn3 : c + d ≠ 0 := fun h => H2 (by linear_combination (c - d) * h)
  have hn4 : f * ((k1 : 𝕜) / 2 + 1) * (c ^ 2 + -1 * d ^ 2) * I.root (a + b * I.sin
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) * (c ^ 2 + -1 * d ^ 2) * I.root (a + b * I.sin (e + f * x)) 2 =
        (1 / 2) * ((k1 : 𝕜) + 2) * f * I.root (a + b * I.sin (e + f * x)) 2 * (c - d) * (c + d) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H6)) ((L.root_ne_zero H9 H8))) (hn2)) (hn3)
  have hn5 : 2 * b * ((k1 : 𝕜) / 2 + 1) * (c ^ 2 + -1 * d ^ 2) ≠ 0 := by
    rw [show 2 * b * ((k1 : 𝕜) / 2 + 1) * (c ^ 2 + -1 * d ^ 2) = ((k1 : 𝕜) + 2) * b * (c - d) *
        (c + d) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H5)) (hn2)) (hn3)
  refine ⟨⟨H9, hp1.1⟩, ⟨⟨⟨hp1.1, H9, hn4⟩, hn5⟩, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a * d - b * c) *
      (a * d * (k1 : 𝕜) + 2 * a * d - b * c + b * d * I.sin (e + f * x) * (k1 : 𝕜) + b * d * I.sin
      (e + f * x)))) / (I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 2) * (c - d) * (c + d) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a * c * d *
      (k1 : 𝕜) + 3 * a * c * d + a * d ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) + 3 * a * d ^ 2 * I.sin
      (e + f * x) - b * c ^ 2 - b * c * d * I.sin (e + f * x) * (k1 : 𝕜) - 3 * b * c * d * I.sin
      (e + f * x) - b * d ^ 2 * (k1 : 𝕜) - 2 * b * d ^ 2))) / (b * I.root (a + b * I.sin
      (e + f * x)) 2 * ((k1 : 𝕜) + 2) * (c - d) * (c + d))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (c + d * I.sin
      (e + f * x)) * (a * d * (k1 : 𝕜) + 3 * a * d - b * c + b * d * I.sin (e + f * x) *
      (k1 : 𝕜) + 2 * b * d * I.sin (e + f * x)))) / (b * I.root (a + b * I.sin (e + f * x)) 2 *
      ((k1 : 𝕜) + 2) * (c - d) * (c + d) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H8)
  have hn6 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  have hn7 : c - d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : c + d ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : c ^ 2 + -1 * d ^ 2 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : c - d = D4 at *
  generalize eD5 : c + d = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))⟩,
    ((rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))⟩,
    ((rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.body)
      rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.result rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6⟩ := hc
  have hv1 : a * d + b * c ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 H4))
      (by linear_combination (-1) * ((a * d - b * c) * h + (-d ^ 2) * hq1))
  obtain ⟨H7, H8, H9, H10⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (c + d * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) 1 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true] at H10 ⊢
  have hn1 : f * (b * c + a * d) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * (b * c + a * d) * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
        (e + f * x)) 2 = f * I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
        (e + f * x)) 2 * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) ((L.root_ne_zero H8 H7))) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H9)))) (hv1)
  refine ⟨⟨⟨⟨H8, hr1⟩, hn1⟩, fun _ => H7, fun _ => (L.pow.ne_zero _ _ H9)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b ^ 2 * (a * d + b * c + 2 * b * d * I.sin (e + f * x))) / (I.root
      (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)) * (c + d * I.sin (e + f * x)) * (a * d + b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H8
  refine eq_of_eq_add_mul_sub ((-1) / (I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin
      (e + f * x)) 2 * (c + d * I.sin (e + f * x)))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(a * d) - b * c - 2 * b * d * I.sin (e + f * x)) / (I.root
      (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin
      (e + f * x)) * (c + d * I.sin (e + f * x)) * (a * d + b * c))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H8 H7)
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H9))
  have hn2 : b * c + a * d ≠ 0 := fun h => hv1 (by linear_combination h)
  have hx3 : c + d * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : b * c + a * d = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : c + d * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.heads rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

theorem rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.heads rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm .complex :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))⟩,
    ((rubi04_01_02_01Rule038SqrtOfLinearInSinOverThreeHalvesPowerOfLinearInSinClosedForm_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _).antiderivative_holds_of_no_integrals⟩⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W : SineRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.conditions rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.body rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.result rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H2, H4, H6⟩ := hc
  obtain ⟨H7, H8, H9⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H8 H9
  have hn2 : c - d ≠ 0 := fun h => H2 (by linear_combination (c + d) * h)
  have hn3 : c + d ≠ 0 := fun h => H2 (by linear_combination (c - d) * h)
  have hn4 : c ^ 2 - d ^ 2 ≠ 0 := by
    rw [show c ^ 2 - d ^ 2 = (c - d) * (c + d) by ring]
    exact mul_ne_zero (hn2) (hn3)
  have hn5 : c + d * I.sin (e + f * x) ≠ 0 := fun h => W.add_mul_sin_ne_zero_of_sqrt_defined c d e f x H4 hn4
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1) (by linear_combination 1 * h)
  have hn6 : c + d * I.sin (e + f * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn8 : I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root (c + d * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (H9) ((L.root_ne_zero H7 hn6))
  refine ⟨⟨⟨H8, H7, (L.root_ne_zero H7 hn6)⟩, ⟨H8, H7⟩, hn8⟩, ⟨H6, H6⟩, ?_⟩
  have hx1 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn6)
  have hs1 := L.root_sq _ H7
  have hs2 := L.root_sq _ H8
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : c = -(d * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_real : rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion.HoldsForAllExponents .complex := rubi04_01_02_01Rule044SqrtOfLinearInSinOverSqrtOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-! ### The rules where a power with an integer exponent has its usual value at base 0 -/

/-- integration.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:30"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2))))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.var "n"))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "b")) (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.app2 .add (.var "n") (.int 1)))) (.app2 .mul (.app2 .mul (.pow (.var "a") (.int 2)) (.var "d")) (.app2 .add (.var "m") (.var "n")))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.app2 .add (.app2 .add (.app2 .mul (.int 3) (.var "m")) (.app2 .mul (.int 2) (.var "n"))) (.app2 .mul (.int (-1)) (.int 2)))))) (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  independent := ["a", "b", "c", "d", "e", "f", "n", "m"]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.var "m") (.var "n")) (.int 0),
    .eq (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "m") (.int (-2)))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "m") (.int 1)]
  priority := 18608
  description := "RUBI 4.1.2.1 #30"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:30" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#30"

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- 4.1.2.1 #30 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.conditions rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.result rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.conditions ++ [.ne (.var "m") (.int 0), .ne (.var "m") (.int 1)]) rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.body rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.result
      rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero_or_identity R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  have i0 : I.toInt? (0 : 𝕜) = some 0 := by simpa using I.toInt?_cast 0
  refine (fun q r => ⟨q.1, q.2.1, q.2.2, r⟩ : (_ ∧ _ ∧ _) → _ → _) ?_ ?_
  · integer_reading [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction] at hc h0
    clear hF h i0
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e,
      env "f" = f, env "m" = m, env "n" = n at *
    casesm* _ ∧ _
    casesm* Exists _, And _ _
    subst_vars
    try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
    integer_obligations []
  by_cases hab : env "a" = 0 ∧ env "b" = 0
  · -- the first base is 0 everywhere, and both sides are 0
    obtain ⟨ha, hb⟩ := hab
    integer_reading [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction] at hc h0
    obtain ⟨k, hk, hk0⟩ : ∃ k : ℤ, env "m" = k ∧ 0 < k := by
      clear hF h
      casesm* _ ∧ _
      casesm* Exists _, And _ _
      refine ⟨_, by assumption, ?_⟩
      simp_all
      omega
    have h1 : (0 : 𝕜) ^ k = 0 := zero_zpow k hk0.ne'
    exact .inr (by simp [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction, eval, derivativeExpr, ha, hb, hk, I.toInt?_cast, h1])
  left
  integer_reading [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction] at hc h0
  clear hF h i0
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = derivativeExpr, env "e" = e,
    env "f" = f, env "m" = m, env "n" = n at *
  casesm* _ ∧ _
  casesm* Exists _, And _ _
  subst_vars
  try simp only [Int.cast_eq_zero, Int.cast_eq_one] at *
  have z0 := T.eventually_add_mul_sin_ne_zero_of_or e hab (f := f) (by assumption) t
  have z1 := T.eventually_add_mul_sin_linear_ne_zero c e (b := derivativeExpr) (by assumption) (f := f) (by assumption) t
  integer_obligations [z0, z1]

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate.Holds .real :=
  rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_real

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate.Holds .complex :=
  rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_complex

end

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .real :=
  CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction) rfl [] (by simp [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction, rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate]) (by simp) rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_real

theorem rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents .complex :=
  CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction) rfl [] (by simp [rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction, rubi04_01_02_01Rule030TwoPowersOfLinearInSinReductionNondegenerate]) (by simp) rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction_holds_complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction, rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_complex_integer_exponents : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction, rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction, rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction, rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction_holds_real_integer_exponents : rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 1))) (.int 0))]
    (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction, rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h1 := h (.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h2 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h3 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitution_holds_real_integer_exponents : rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitution, rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate]) (by simp)
    rubi04_01_02_01Rule049OneOverTwoSqrtsOfLinearInSinSubstitutionNondegenerate_holds_real_integer_exponents
