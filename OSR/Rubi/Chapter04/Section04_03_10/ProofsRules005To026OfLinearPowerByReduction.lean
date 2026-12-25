module

public import OSR.Rubi.Chapter04.Section04_03_10.StatedRules005To028
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.ExponentialForm
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Syntax
import OSR.Toolkit.Tangent
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.10: proofs (core v2 layout, docs/core-v2.md) -/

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
       all_goals first | (apply _root_.OSR.Rubi.Section06_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

def rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate : CalculusRule := { rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction with
  id := "integration.rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate"
  conditions := rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction.conditions ++ [.ne (.var "d") (.int 0)] }

theorem Section04_03_10.linear_over_square_of_linear_in_tangent_identity {a b d f R T C S : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hr : R ≠ 0) (hD : a+b*T ≠ 0) (hc : C ≠ 0) (iso : a^2+b^2=0)
    (circle : S^2+C^2=1) (tangent : T*C=S) :
    -(-(d*d*(a+b*T) + d*R*(b*(1/C^2*f))) / (d*R*(a+b*T))^2) +
      (f/(b*d))*((C^2-S^2)*R⁻¹) - (f/(a*d))*((2*S*C)*R⁻¹) = (R^2*(a+b*T))⁻¹ := by
  have cancel : (a*(C^2-S^2)-b*(2*S*C))*((a+b*T)*C)^2 = -a*b^2 := by
    rw [add_mul,mul_assoc b T C,tangent]
    grobner
  field_simp [ha,hb,hd,hr,hD,hc]
  grobner

theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.body rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.result rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals
  intro env guards t source
  let a := env "a"
  let b := env "b"
  let d := env "d"
  let f := env "f"
  let R (v : ℂ) := env "c"+d*v
  let u (v : ℂ) := env "e"+f*v
  let D (v : ℂ) := a+b*Complex.tan (u v)
  have iso : a^2+b^2=0 := by
    have g := guards _ (show rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions[0]! ∈ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction])
    simpa [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,Condition.Holds,Defined,eval,FieldInterpretation.complex,a,b] using g
  have hd : d ≠ 0 := by
    have g := guards _ (show rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions[1]! ∈ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.conditions by simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction])
    simpa [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,Condition.Holds,Defined,eval,FieldInterpretation.complex,d] using g
  have dom (z : ℂ) (hz : Defined FieldInterpretation.complex (Function.update env "x" z) rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.body) :
      Complex.cos (u z) ≠ 0 ∧ R z ≠ 0 ∧ D z ≠ 0 := by
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,Defined,eval,FieldInterpretation.complex] at hz
    exact ⟨hz.1,hz.2.1,hz.2.2⟩
  obtain ⟨hc,hr,hD⟩ := dom t source.self_of_nhds
  have ha : a ≠ 0 := by
    intro h; rw [h] at iso; simp at iso; simp [D,h,iso] at hD
  have hb : b ≠ 0 := by
    intro h; rw [h] at iso; simp at iso; exact ha iso
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> filter_upwards [source] with v hv <;>
      simpa [Defined,eval,FieldInterpretation.complex,R,d] using (dom v hv).2.1
  · filter_upwards [source] with v hv
    obtain ⟨hC,hR,hW⟩ := dom v hv
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,Defined,eval,FieldInterpretation.complex,assignmentWithIntegralValues]
    tauto
  · have h1 := slopes _ (show rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals[0]! ∈ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction])
    have h2 := slopes _ (show rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals[1]! ∈ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals by simp [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction])
    have dbl (v : ℂ) : 2*env "e"+2*env "f"*v = 2*u v := by dsimp [u,f]; ring
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,eval,FieldInterpretation.complex,dbl] at h1 h2
    have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.integrals.map Prod.fst) Φ "x" v) rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate.result) =
        fun v => -(d*R v*D v)⁻¹ + f/(b*d)*Φ "osrIntegral1" v - f/(a*d)*Φ "osrIntegral2" v := by
      funext v
      norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,eval,FieldInterpretation.complex,assignmentWithIntegralValues,R,D,u,a,b,d,f,div_eq_mul_inv]
      ring
    rw [hfun]
    have dr : HasDerivAt R d t := by simpa [R] using ((hasDerivAt_id' t).const_mul d).const_add (env "c")
    have du : HasDerivAt u f t := by simpa [u] using ((hasDerivAt_id' t).const_mul f).const_add (env "e")
    have dd := (((Complex.hasDerivAt_tan hc).comp t du).const_mul b).const_add a
    have deriv := (((((dr.const_mul d).mul dd).inv (mul_ne_zero (mul_ne_zero hd hr) hD)).neg).add (h1.const_mul (f/(b*d)))).sub (h2.const_mul (f/(a*d)))
    apply deriv.congr_deriv
    have ht : Complex.tan (u t)*Complex.cos (u t) = Complex.sin (u t) := by rw [Complex.tan_eq_sin_div_cos]; field_simp
    have alt := Section04_03_10.linear_over_square_of_linear_in_tangent_identity (f:=f) ha hb hd hr hD hc iso (Complex.sin_sq_add_cos_sq _) ht
    rw [Complex.cos_two_mul',Complex.sin_two_mul]
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReductionNondegenerate,rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction,eval,FieldInterpretation.complex]
    rw [mul_inv_rev] at alt
    convert alt using 1
    ring

end

section
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def Section04_03_10.sampleWithBImaginaryUnit (s : String) : ℂ :=
  if s = "b" then Complex.I else if s = "a" ∨ s = "c" then 1 else 0

/-- counterexample: The source denominator is 1 and the result divides by d=0. -/
theorem rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction_not_holds_complex_integer_exponents : ¬ rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction.Holds .complex := by
  apply SourceComplex.not_holds_of_antiderivRec_result_undefined rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction rfl Section04_03_10.sampleWithBImaginaryUnit (0:ℂ)
  · intro j hj
    simp only [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  · norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq]
  · filter_upwards with w
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq]
  · intro Φ
    norm_num [rubi04_03_10Rule009OneOverProductOfLinearSquaredAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq, assignmentWithIntegralValues]

/-- counterexample: The source denominator is 1 and the result divides by d=0. -/
theorem rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction_not_holds_complex_integer_exponents : ¬ rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction.Holds .complex := by
  apply SourceComplex.not_holds_of_antiderivRec_result_undefined rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction rfl Section04_03_10.sampleWithBImaginaryUnit (0:ℂ)
  · intro j hj
    simp only [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl <;> rfl
  · norm_num [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq]
  · filter_upwards with w
    norm_num [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq]
  · intro Φ
    norm_num [rubi04_03_10Rule012OneOverProductOfLinearAndLinearInTanReduction, Section04_03_10.sampleWithBImaginaryUnit, Condition.Holds, Defined, eval, FieldInterpretation.complex, Complex.I_sq, assignmentWithIntegralValues]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "m")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["b", "c", "d", "e", "f", "m", "n"]
  conditions := [.gt (.var "n") (.int 1),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)]
  priority := 12918
  description := "RUBI 4.3.10 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:5" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#5"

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
local macro "nextPower" h:term : tactic =>
  `(tactic| first | (left; assumption) | (right; omega) | (exact ($h).elim Or.inl (by intro hk; right; omega)))
local macro "trigObligation" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> trigDomain))

set_option maxHeartbeats 1600000 in
theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.conditions rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.body rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.integrals
  refine two_integral_reduction_holds_on_open DerivativeLaws.real _ (leftSummandOrSelfOfSum (leftSummandOrSelfOfSum rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result)) (rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.integrals[0]!.2) (rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.integrals[1]!.2) (leftFactorOfLastSummandOrOne (leftSummandOrSelfOfSum rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result)) (leftFactorOfLastSummandOrOne rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : FieldInterpretation.real.toInt? (env "m") with _ | m
  · have h := hF.self_of_nhds
    trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, eval, hm] at h
  have em := (FieldInterpretation.real.toInt?_eq _ _).mp hm
  rcases hn : FieldInterpretation.real.toInt? (env "n") with _ | n
  · have h := hF.self_of_nhds
    trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, eval, hn] at h
  have en := (FieldInterpretation.real.toInt?_eq _ _).mp hn
  have u0 : FieldInterpretation.real.toInt? ((env "m" + (-1))) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u1 : FieldInterpretation.real.toInt? ((env "n" + -1)) = some (n - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u2 : FieldInterpretation.real.toInt? (((env "n" + -1) + (-1))) = some (n - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have u3 : FieldInterpretation.real.toInt? ((env "m" + -1)) = some (m - 1) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [em]; castExponent)
  have u4 : FieldInterpretation.real.toInt? ((env "n" + -2)) = some (n - 2) :=
    (FieldInterpretation.real.toInt?_eq _ _).mpr (by simp only [en]; castExponent)
  have intNeg3 : FieldInterpretation.real.toInt? (-3 : ℝ) = some (-3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg2 : FieldInterpretation.real.toInt? (-2 : ℝ) = some (-2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have intNeg1 : FieldInterpretation.real.toInt? (-1 : ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int0 : FieldInterpretation.real.toInt? (0 : ℝ) = some (0) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int1 : FieldInterpretation.real.toInt? (1 : ℝ) = some (1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int2 : FieldInterpretation.real.toInt? (2 : ℝ) = some (2) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int3 : FieldInterpretation.real.toInt? (3 : ℝ) = some (3) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have int4 : FieldInterpretation.real.toInt? (4 : ℝ) = some (4) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have g0 := hcs (.gt (.var "n") (.int 1)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g0
  have G0 : (1 : ℤ) < n := by
    change (1 : ℝ) < env "n" at g0
    rw [en] at g0
    exact_mod_cast g0
  have g1 := hcs (.gt (.var "m") (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g1
  have G1 : (0 : ℤ) < m := by
    change (0 : ℝ) < env "m" at g1
    rw [em] at g1
    exact_mod_cast g1
  have g2 := hcs (.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate])
  trigSimp [Condition.Holds, Defined, eval, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at g2
  have hdom := hF.self_of_nhds
  trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4] at hdom
  have domm : m < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okm : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by by_cases h : m<0; exact Or.inl (domm h); exact Or.inr (by omega)
  have domn : n < 0 → ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    trigSimp [ne_eq, mul_eq_zero, not_or] at hdom ⊢
    clear * - hdom
    tauto
  have okn : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ n := by by_cases h : n<0; exact Or.inl (domn h); exact Or.inr (by omega)
  have negm8 : (m - 1) < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm8 : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ (m - 1) := by
    by_cases h : (m - 1) < 0
    · exact Or.inl (negm8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm8 posm8
  have negm9 : m < 0 → ((env "c" + (env "d" * t))) ≠ 0 := by
    intro h
    negativeDomain domm
  have posm9 : ((env "c" + (env "d" * t))) ≠ 0 ∨ 0 ≤ m := by
    by_cases h : m < 0
    · exact Or.inl (negm9 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negm9 posm9
  have negn7 : (n - 2) < 0 → ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn7 : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (n - 2) := by
    by_cases h : (n - 2) < 0
    · exact Or.inl (negn7 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn7 posn7
  have negn8 : (n - 1) < 0 → ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 := by
    intro h
    negativeDomain domn
  have posn8 : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ 0 ≤ (n - 1) := by
    by_cases h : (n - 1) < 0
    · exact Or.inl (negn8 h)
    · exact Or.inr (by omega)
  trigSimp [ne_eq, mul_eq_zero, not_or] at negn8 posn8
  clear hF hcs
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigObligation (trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4])
  · trigSimp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, Defined, IsDifferentiable, leftSummandOrSelfOfSum, leftFactorOfLastSummandOrOne, eval, Expr.varList, hm, hn, u0, u1, u2, u3, u4, intNeg3, intNeg2, intNeg1, int0, int1, int2, int3, int4, derivativeExpr]
    have trig : (FieldInterpretation.real.sin ((env "e" + (env "f" * t))))^2 + (FieldInterpretation.real.cos ((env "e" + (env "f" * t))))^2 = 1 := Real.sin_sq_add_cos_sq _
    have hc : FieldInterpretation.real.cos ((env "e" + (env "f" * t))) ≠ 0 := by assumption
    have sec : (FieldInterpretation.real.cos ((env "e" + (env "f" * t)))^2)⁻¹ = 1+(FieldInterpretation.real.tan ((env "e" + (env "f" * t))))^2 := by
      rw [← one_div]
      apply (div_eq_iff (pow_ne_zero 2 hc)).mpr
      exact (Real.one_add_tan_sq_mul_cos_sq_eq_one hc).symm
    simp only [sec]
    have stepm8 : ((env "c" + (env "d" * t)))^m = ((env "c" + (env "d" * t)))^(m - 1)*((env "c" + (env "d" * t))) := by
      have ix : (m - 1) + 1 = m := by omega
      have ok : ((env "c" + (env "d" * t))) ≠ 0 ∨ (m - 1) + 1 ≠ 0 := by
        nextPower okm
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "c" + (env "d" * t))) (m - 1) ok
    have stepn7 : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^(n - 1) = ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^(n - 2)*((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) := by
      have ix : (n - 2) + 1 = (n - 1) := by omega
      have ok : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ (n - 2) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) (n - 2) ok
    have stepn8 : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^n = ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^(n - 1)*((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) := by
      have ix : (n - 1) + 1 = n := by omega
      have ok : ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) ≠ 0 ∨ (n - 1) + 1 ≠ 0 := by
        nextPower okn
      simpa only [ix] using zpow_succ_eq_zpow_mul_self ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t))))) (n - 1) ok
    simp only [stepm8] at *
    simp only [stepn8] at *
    simp only [stepn7] at *
    generalize ((env "c" + (env "d" * t)))^(m - 1) = M8 at ⊢
    generalize ((env "b" * FieldInterpretation.real.tan ((env "e" + (env "f" * t)))))^(n - 2) = N7 at ⊢
    field_simp
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction with non-degeneracy conditions (numerically checked) -/
def rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))) (.pow (.app2 .mul (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "c")) (.var "f"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "a")) (.var "d")) (.var "f")) (.var "x"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)]
  priority := 12687
  description := "RUBI 4.3.10 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n:17" "4 Trig functions/4.3 Tangent/4.3.10 (c+d x)^m (a+b tan)^n.m#17"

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

theorem rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate_holds_real_integer_exponents : rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.body
    rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.result rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 + env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))
      (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hdab := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a")
    (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hdab
  have hfab := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2))
    (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hfab
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.body →
      Real.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Real.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h ⊢
    try tauto
  · simp only [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.result) = fun w => -(env "c" + env "d" * w) ^ 2 *
            (2 * env "d" * (env "a" ^ 2 + env "b" ^ 2))⁻¹ + -(env "b") * (env "c" + env "d" * w) *
            (env "f" * (env "a" ^ 2 + env "b" ^ 2) *
            (env "a" + env "b" * Real.tan (env "e" + env "f" * w)))⁻¹ +
            (env "f" * (env "a" ^ 2 + env "b" ^ 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_real_tan_linear (env "e") (env "f") t h0.1
    have hV := hasDerivAt_const_add_mul_variable (env "c") (env "d") t
    have hA2 := (((hT.const_mul (env "b")).const_add (env "a")).const_mul
      (env "f" * (env "a" ^ 2 + env "b" ^ 2))).inv (mul_ne_zero (mul_ne_zero hf hab) h0.2)
    refine ((((hV.pow 2).neg.mul_const _).add ((hV.const_mul _).mul hA2)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Real.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

theorem rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents : rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.conditions rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.body
    rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.result rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.integrals
  intro env hc t hF
  have hab : env "a" ^ 2 + env "b" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0))
      (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] using h
  have hdab := hc (.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a")
    (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
  have hd : env "d" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hdab
  have hfab := hc (.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2))
    (.pow (.var "b") (.int 2)))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate])
  have hf : env "f" ≠ 0 := by intro h0; simp [Condition.Holds, Defined, eval, h0] at hfab
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.body →
      Complex.cos (env "e" + env "f" * w) ≠ 0 ∧ env "a" + env "b" *
          Complex.tan (env "e" + env "f" * w) ≠ 0 := by
    intro w h
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two] at h ⊢
    try tauto
  · simp only [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ1 := hΦ
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate.result) = fun w => -(env "c" + env "d" * w) ^ 2 *
            (2 * env "d" * (env "a" ^ 2 + env "b" ^ 2))⁻¹ + -(env "b") * (env "c" + env "d" * w) *
            (env "f" * (env "a" ^ 2 + env "b" ^ 2) *
            (env "a" + env "b" * Complex.tan (env "e" + env "f" * w)))⁻¹ +
            (env "f" * (env "a" ^ 2 + env "b" ^ 2))⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    rw [hfun]
    have h0 := hD t hF.self_of_nhds
    have hT := Toolkit.hasDerivAt_complex_tan_linear (env "e") (env "f") t h0.1
    have hV := hasDerivAt_const_add_mul_variable (env "c") (env "d") t
    have hA2 := (((hT.const_mul (env "b")).const_add (env "a")).const_mul
      (env "f" * (env "a" ^ 2 + env "b" ^ 2))).inv (mul_ne_zero (mul_ne_zero hf hab) h0.2)
    refine ((((hV.pow 2).neg.mul_const _).add ((hV.const_mul _).mul hA2)).add (hΦ1.const_mul _)).congr_deriv ?_
    simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    obtain ⟨-, hD0⟩ := h0
    generalize Complex.tan (env "e" + env "f" * t) = T at hD0 ⊢
    generalize hE : env "a" + env "b" * T = Dz at hD0 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.10 #7: rewriting as the same integral. -/
theorem rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated.conditions
      rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated.body rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated.result
      rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_real : rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_complex : rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .complex :=
  rubi04_03_10Rule007LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.3.10 #24: rewriting as the same integral. -/
theorem rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.conditions
      rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.body rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.result
      rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_real : rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .real :=
  rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_complex : rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated.HoldsForAllExponents .complex :=
  rubi04_03_10Rule026LinearPowerTimesPowerOfLinearInTanUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus

/-- `rubi4310r6` with the condition `f ≠ 0`. -/
def rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate : CalculusRule :=
  { rubi04_03_10Rule006LinearPowerTimesTanPowerReduction with
    id := rubi04_03_10Rule006LinearPowerTimesTanPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 0)] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.3.10 #6: splitting into two integrals. -/
theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate.body
        rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate.result
      rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate, rubi04_03_10Rule006LinearPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hba.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).fun_add
    ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + 1) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + 2) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  have hp3 : P.pow (c + d * t) (m + (-1)) = P.pow (c + d * t) m / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (c + d * t) (m + (-1)) = W4 at *
  generalize P.pow (c + d * t) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : c + d * t = z1 at *
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.3.10 #5: splitting into two integrals. -/
theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.conditions
      rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.body
      rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.result rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨-, -, hn1, hn2⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hb3n := hb3.mono fun x h => K.defined_add_neg_two h
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  have ht := tand e f t hb2.self_of_nhds
  refine ((((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hb1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v)) hb3m.self_of_nhds
    (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).add
    ((h2.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb30, K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb30]
  generalize P.pow (b * I.tan (e + f * t)) n = W
  generalize P.pow (c + d * t) m = U
  generalize I.tan (e + f * t) = tn at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz3 : b * tn = z3 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz1 hz3
  clear hn1 hn2 hb10 hb30
  grind

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_real : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear

theorem rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_complex : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_10Rule008LinearPowerOverLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule008LinearPowerOverLinearInTanReduction.conditions rubi04_03_10Rule008LinearPowerOverLinearInTanReduction.body rubi04_03_10Rule008LinearPowerOverLinearInTanReduction.result rubi04_03_10Rule008LinearPowerOverLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule008LinearPowerOverLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule008LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e,
      env "f" = f at *
  obtain ⟨hq1, Hg1, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := m + -1) (r := P.pow (c + d * x) m * (c + d * x)⁻¹) 1
      (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := m + -1 * 1) (r := P.pow (c + d * x) m *
      (c + d * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg1 Hg1
      (by push_cast; linear_combination h)
  have hn2 : 2 * a * d * (m + 1) ≠ 0 := by
    rw [show 2 * a * d * (m + 1) = 2 * a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H1)) (hn1)
  refine ⟨⟨hp4.1, H6, H7⟩, ⟨⟨⟨⟨hp1.1, hn2⟩, H5, H6, mul_ne_zero (mul_ne_zero (mul_ne_zero
      (by norm_num) (H3)) (H4)) (H7)⟩, mul_ne_zero (mul_ne_zero (by norm_num) (H3)) (H4)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H6 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * x) m * I.tan (e + f * x) ^ 2) / (2 * a * (a + b * I.tan
      (e + f * x)) ^ 2)) hq1 ?_
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  generalize P.pow (c + d * x) m = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : c + d * x = D2 at *
  generalize eD3 : a + b * X2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_10Rule008LinearPowerOverLinearInTanReduction_holds_complex : rubi04_03_10Rule008LinearPowerOverLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_10Rule008LinearPowerOverLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.conditions rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.body rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.result rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule010LinearPowerOverLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule010LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "e" = e,
      env "f" = f at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := m + 2) (r := P.pow (c + d * x) m *
      (c + d * x) ^ 2) 1 2 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * x) (e := m + 1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * x) (e := m + 2 + -1) (r := P.pow (c + d * x) m *
      (c + d * x)) 1 1 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * x) (e := m + 1 + -1) (r := P.pow (c + d * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : m + 2 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn3 : b * d ^ 2 * (m + 1) * (m + 2) ≠ 0 := by
    rw [show b * d ^ 2 * (m + 1) * (m + 2) = b * (m + 1) * (m + 2) * d ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H4) (hn1)) (hn2)) (pow_ne_zero _ H2)
  have hn4 : d * (m + 1) * (a + b * I.tan (e + f * x)) ≠ 0 := by
    rw [show d * (m + 1) * (a + b * I.tan (e + f * x)) = (m + 1) * d * (a + b * I.tan
        (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero (hn1) (H2)) (H8)
  have hn5 : a * d * (m + 1) ≠ 0 := by
    rw [show a * d * (m + 1) = a * d * (m + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) (hn1)
  refine ⟨⟨hp2.1, H7, H8⟩, ⟨⟨⟨⟨hp1.1, hn3⟩, hp2.1, H7, hn4⟩, hn5⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * x) m * f * (a + 2 * b * I.tan (e + f * x)) *
      (c + d * x)) / (a * b * d * (m + 1) * (a + b * I.tan (e + f * x)) ^ 2)) hq1 ?_
  have hn6 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : m + 2 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (c + d * x) m = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : m + 2 = D2 at *
  generalize eD3 : a + b * X2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_03_10Rule010LinearPowerOverLinearInTanReduction_holds_complex : rubi04_03_10Rule010LinearPowerOverLinearInTanReduction.HoldsForAllExponents .complex := rubi04_03_10Rule010LinearPowerOverLinearInTanReduction_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.conditions rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.body rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.result rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  have hq1 := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H6 H7
  have H2 : a ≠ 0 := by
    rintro rfl
    have hb : b = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hq1)
    exact hn1 (by rw [hb, zero_mul, add_zero])
  have hp1 := L.pow_eq_of_half_integer_exponent (v := a + b * I.tan (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x))) 1 (L.root_pow _ _ H6 hn1)
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨H5, H6⟩, (L.fn.sec_of _ (L.fn.tan_ne _ H5)), ⟨H5, Or.inr hp1.1⟩, mul_ne_zero (H7) (hn1)⟩, mul_ne_zero (by norm_num) (H2), ?_⟩
  have hs1 := L.root_sq _ H6
  refine eq_of_eq_add_mul_sub ((c + d * x) / (2 * a * I.root (a + b * I.tan (e + f * x)) 2)) hs1 ?_
  refine eq_of_eq_add_mul_sub ((I.tan (e + f * x) ^ 2 * (c + d * x)) / (2 * a * I.root (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x)))) hq1 ?_
  refine eq_of_eq_add_mul_sub ((-(a * (c + d * x))) / (2 * I.root (a + b * I.tan (e + f * x)) 2 * (a + b * I.tan (e + f * x)))) (L.fn.tan_sq_sec (L.fn.tan_ne _ H5)) ?_
  generalize I.tan (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize I.fn .sec (e + f * x) = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_holds_complex : rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion.HoldsForAllExponents .complex := rubi04_03_10Rule023LinearOverSqrtOfLinearInTanExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction_holds_complex_integer_exponents : rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction, rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction_holds_real_integer_exponents : rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0)), (.ne (.app2 .mul (.var "f") (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2)))) (.int 0))]
    (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction, rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h2 := h (.ne (.var "a") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      have h4 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule019LinearOverSquareOfLinearInTanReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_10Rule019LinearOverSquareOfLinearInTanReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy_holds_complex : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy_holds_real : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy_holds_real_integer_exponents : rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "f") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.int 0))]
    (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy, rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.gt (.var "n") (.int 1)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_10Rule005LinearPowerTimesTanPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_10Rule006LinearPowerTimesTanPowerReduction_holds_complex : rubi04_03_10Rule006LinearPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_03_10Rule006LinearPowerTimesTanPowerReduction, rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_10Rule006LinearPowerTimesTanPowerReduction_holds_real : rubi04_03_10Rule006LinearPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_03_10Rule006LinearPowerTimesTanPowerReduction, rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_03_10Rule006LinearPowerTimesTanPowerReductionNondegenerate_holds_real

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit


private theorem rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.conditions rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.body rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.result rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule013LinearPowerOverLinearInTanReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule013LinearPowerOverLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  obtain ⟨hab, hm, d0, a0, b0, f0⟩ := hc
  obtain ⟨hP, hT, hW⟩ := hF
  have ι0 : (a * b⁻¹) ^ 2 = -1 := by field_simp; linear_combination hab
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I (a * b⁻¹) (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H ι0 _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp 2 (2 * a * b⁻¹ * (e + f * x)) (by push_cast; ring)
  have c1 := L.fn.tan_ne _ hT
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => c1 (by rw [c0]; field_simp; linear_combination h)
  have core : a + b * I.tan (e + f * x) = 2 * a * (X0 ^ 2 + 1)⁻¹ := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hm1 : m + 1 ≠ 0 := fun h => hm ⟨-1, by push_cast; linear_combination h⟩
  refine ⟨⟨hP, b0⟩, ⟨⟨L.pow.defined_add_one hP, ⟨a0, d0⟩, hm1⟩, a0⟩, ?_⟩
  rw [add_sub_cancel_right, x0, core]
  field_simp
  ring

/-- This reduction uses no extra heads. -/
def rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.heads : List HeadSemantics := []

/-- Instance: `a = i`, `b = c = d = f = 1`, `e = 0` and `m = 1/2`, near `x = 0`. -/
theorem rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.heads rubi04_03_10Rule013LinearPowerOverLinearInTanReduction .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule013LinearPowerOverLinearInTanReduction.heads], fun E _ =>
    rubi04_03_10Rule013LinearPowerOverLinearInTanReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E)⟩


private theorem rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.conditions rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.body rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.result rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hab : a ^ 2 + b ^ 2 = 0 := by tauto
  have a0 : a ≠ 0 := by tauto
  have b0 : b ≠ 0 := by tauto
  have hT : I.tanDefined (e + f * x) := by tauto
  have ι0 : (a * b⁻¹) ^ 2 = -1 := by field_simp; linear_combination hab
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I (a * b⁻¹) (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H ι0 _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp 2 (2 * a * b⁻¹ * (e + f * x)) (by push_cast; ring)
  have c1 := L.fn.tan_ne _ hT
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => c1 (by rw [c0]; field_simp; linear_combination h)
  have core : a + b * I.tan (e + f * x) = 2 * a * (X0 ^ 2 + 1)⁻¹ := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have d1 : I.cos (2 * e + 2 * f * x) = (X0 ^ 2 + (X0 ^ 2)⁻¹) * 2⁻¹ := by
    rw [show 2 * e + 2 * f * x = 2 * (e + f * x) by ring, L.fn.cos_two, s0]
    field_simp
    linear_combination (-(X0 ^ 2 - 1) ^ 2) * hab
  have d2 : I.sin (2 * e + 2 * f * x) = -(a * b⁻¹) * (X0 ^ 2 - (X0 ^ 2)⁻¹) * 2⁻¹ := by
    rw [show 2 * e + 2 * f * x = 2 * (e + f * x) by ring, L.fn.sin_two, s0, c0]
    field_simp
    ring
  have hcore : (2 * a)⁻¹ + I.cos (2 * e + 2 * f * x) * (2 * a)⁻¹ + I.sin (2 * e + 2 * f * x) * (2 * b)⁻¹ = (a + b * I.tan (e + f * x))⁻¹ := by
    have coeff : -(a * b⁻¹) * (2 * b)⁻¹ = (2 * a)⁻¹ := by
      field_simp
      linear_combination -hab
    rw [d1, d2, core]
    simp only [mul_assoc] at coeff ⊢
    -- Collect the coefficients of the two exponential terms.
    rw [show -(a * b⁻¹) * ((X0 ^ 2 - (X0 ^ 2)⁻¹) * (2⁻¹ * (2 * b)⁻¹)) =
        (X0 ^ 2 - (X0 ^ 2)⁻¹) * 2⁻¹ * (2 * a)⁻¹ by
      calc
        _ = (X0 ^ 2 - (X0 ^ 2)⁻¹) * 2⁻¹ * (-(a * b⁻¹) * (2 * b)⁻¹) := by ring
        _ = _ := by rw [← mul_assoc, ← coeff]; ring]
    simp only [mul_inv, inv_inv, zpow_ofNat]
    ring_nf <;> rfl
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by tauto
  have hb0 : a + b * I.tan (e + f * x) ≠ 0 := by rw [core]; exact mul_ne_zero (mul_ne_zero two a0) (inv_ne_zero D0)
  rw [hcore, show -(j : 𝕜) = ((-j : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨hF.1, by tauto, L.pow.int_defined _ _ (inv_ne_zero hb0)⟩, ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]

/-- This rewriting uses no extra heads. -/
def rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.heads : List HeadSemantics := []

/-- Instance: `a = i`, `b = c = d = f = 1`, `e = 0`, `m = −1` and `n = −1`, near `x = 0`. -/
theorem rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.heads rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting.heads], fun E _ =>
    rubi04_03_10Rule014LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E)⟩


private theorem rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (H : EulerFormulaLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.conditions rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.body rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.result rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left, zpow_neg_one, zpow_neg,
    zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero, mul_eq_zero, not_or,
    one_mul, neg_mul, List.append_eq, List.cons_append, List.nil_append, ← sub_eq_add_neg, pow_eq_zero_iff, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  have hab : a ^ 2 + b ^ 2 = 0 := by tauto
  have a0 : a ≠ 0 := by tauto
  have b0 : b ≠ 0 := by tauto
  have hT : I.tanDefined (e + f * x) := by tauto
  have ι0 : (a * b⁻¹) ^ 2 = -1 := by field_simp; linear_combination hab
  obtain ⟨X0, E0⟩ : ∃ X, ExponentialForm I (a * b⁻¹) (e + f * x) X := ⟨_, L.exponentialForm_exp_imaginary_mul H ι0 _⟩
  have X00 := E0.ne
  have s0 := E0.sin (e + f * x) rfl
  have c0 := E0.cos (e + f * x) rfl
  have x0 := E0.exp 2 (2 * a * b⁻¹ * (e + f * x)) (by push_cast; ring)
  have c1 := L.fn.tan_ne _ hT
  have D0 : X0 ^ 2 + 1 ≠ 0 := fun h => c1 (by rw [c0]; field_simp; linear_combination h)
  have core : a + b * I.tan (e + f * x) = 2 * a * (X0 ^ 2 + 1)⁻¹ := by
    rw [L.fn.tan_eq, s0, c0]
    field_simp
    ring
  have two : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hcore : (2 * a)⁻¹ + I.exp (2 * a * b⁻¹ * (e + f * x)) * (2 * a)⁻¹ = (a + b * I.tan (e + f * x))⁻¹ := by
    rw [x0, core]
    simp only [mul_inv, inv_inv, zpow_ofNat]
    ring_nf <;> rfl
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by tauto
  have hb0 : a + b * I.tan (e + f * x) ≠ 0 := by rw [core]; exact mul_ne_zero (mul_ne_zero two a0) (inv_ne_zero D0)
  rw [hcore, show -(j : 𝕜) = ((-j : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨hF.1, by tauto, L.pow.int_defined _ _ (inv_ne_zero hb0)⟩, ?_⟩
  rw [L.pow.pow_int, L.pow.pow_int, inv_zpow, zpow_neg, inv_inv]

/-- This rewriting uses no extra heads. -/
def rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.heads : List HeadSemantics := []

/-- Instance: `a = i`, `b = c = d = f = 1`, `e = 0`, `m = 1` and `n = −1`, near `x = 0`. -/
theorem rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.heads rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting.heads], fun E _ =>
    rubi04_03_10Rule015LinearPowerTimesPowerOfLinearInTanRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E) (EulerFormulaLaw.complexWithHeads E)⟩


end OSR.Rubi
