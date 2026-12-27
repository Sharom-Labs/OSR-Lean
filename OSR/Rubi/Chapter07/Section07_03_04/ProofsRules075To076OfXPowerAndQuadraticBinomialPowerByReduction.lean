module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules068To075WithPowersOfXAndQuadraticBinomialByReduction
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules076To082OfXPowerAndQuadraticBinomialPowerByReduction
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.body rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.result rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.integrals
  intro env gs t source
  have g0 := gs _ (show rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions[0]! ∈ rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions by simp [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
  norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0
  have g1 := gs _ (show rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions[1]! ∈ rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions by simp [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
  norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1
  have g2 := gs _ (show rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions[2]! ∈ rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.conditions by simp [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
  norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g2
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq] at hs
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have hq1 : intValue? (env "q" + (1))=some (q+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [eq];push_cast;ring)
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hm,hq,hq1] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have hm1 : intValue? (env "m" + (-1))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have kq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have bm : 1 < m := by
    have H : (env "m") ≥ 2 := by
      have Q0 : (q:ℝ)≤ -2 := by exact_mod_cast (show q≤ -2 by omega)
      linarith
    have HH : (m:ℝ)>1 := by linarith
    exact_mod_cast HH
  have NZ : (env "m") ≠ 0 := by
    have v : (1:ℝ)<(m:ℝ) := by exact_mod_cast bm
    linarith
  have EQ : (env "q")=-((env "m")+2)/2 := by linarith
  have point (z:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,hq1,hm,hm1,hm2] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.hasDerivAt_artanh_inv_and_ne_zero line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have base : ((env "d")+(env "e")*t^2)≠0 := by
    have hs := source.self_of_nhds
    norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,hq1,hm,hm1,hm2] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,hq1,hm,hm1,hm2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,hq1,hm,hm1,hm2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.integrals[0]! ∈ rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction.integrals by simp [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction])
    norm_num [rubi07_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,hq1,hm,hm1,hm2] at s1  ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have first := ((w0.const_mul (-(env "b"))).mul q1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul ((env "f"))).mul q1).mul aSlope).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := (first.add second).add (s1.const_mul (-(env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←em]
      have wA := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) m (by omega)
      have wB := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) (m-1) (by omega)
      have qA := zpow_add_one₀ base q
      simp only [sub_eq_add_neg] at wA wB
      rw [show m + -2 = m + -1 + -1 by ring,wA,wB,qA]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      simp only [show q+1 + -1=q by ring]
      generalize ((env "d")+(env "e")*t^2)^q = V
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,NZ,hd]
      rw [EQ]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:87"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0)]
  priority := 10025
  description := "RUBI 7.3.1 #87"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:87" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#87"

/-- integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:67"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "m")) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0)]
  priority := 10127
  description := "RUBI 7.3.4 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:67" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#67"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : env "c" * env "d" * env "m" ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2)))
      (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hmq : env "m" + 2 * env "q" + 2 = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2))
      (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hneg : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    at hW'
  obtain ⟨⟨hcz, hd⟩, hm0⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hk : k < -1 := by rw [hq] at hneg; exact_mod_cast hneg
  have hjk : j = -2 * k - 2 := by
    have : (j : ℝ) = -2 * k - 2 := by rw [← hm, ← hq]; linear_combination hmq
    exact_mod_cast this
  have hj : 2 ≤ j := by omega
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hj2 : ¬ j - 2 < 0 := by omega
  have hj2' : ¬ j < 2 := by omega
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have em1' : intValue? (env "m" - 1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have em2 : intValue? (env "m" + -2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have em2' : intValue? (env "m" - 2) = some (j - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkq, Toolkit.intValue_real_two, hj0, hk0] at h
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, em2, eq1, Toolkit.intValue_real_two, hj2, hB.1, hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, em1, eq1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
      hcz, hd, hm0, hj0, hj1, hB.1, hB.2.1, hB.2.2]
  · simp only [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 2) *
        (env "d" + env "e" * t ^ 2) ^ (k + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, em2, eq1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => -env "b" * (env "f" * w) ^ j * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "c" * env "d" * env "m" ^ 2)⁻¹ +
          env "f" * (env "f" * w) ^ (j - 1) * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) *
            (env "c" ^ 2 * env "d" * env "m")⁻¹ +
          -env "f" ^ 2 * (env "m" - 1) * (env "c" ^ 2 * env "d" * env "m")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkm, em1, eq1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body =
        (env "f" * t) ^ j * (env "d" + env "e" * t ^ 2) ^ k *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkm, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hF0 := (hasDerivAt_zpow j _ (Or.inr (by omega))).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hF1 := (hasDerivAt_zpow (j - 1) _ (Or.inr (by omega))).comp t
      ((hasDerivAt_id' t).const_mul (env "f"))
    have hQ := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    refine (((((hF0.const_mul (-env "b")).mul hQ).mul_const _).add
      ((((hF1.const_mul (env "f")).mul hQ).mul hA).mul_const _)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, add_sub_cancel_right]
    have h1 : (env "f" * t) ^ (j - 1) = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 1 := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 1 (by omega)
      rwa [show j - 2 + ((1 : ℕ) : ℤ) = j - 1 by push_cast; ring] at this
    have h2 : (env "f" * t) ^ j = (env "f" * t) ^ (j - 2) * (env "f" * t) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 2) 2 (by omega)
      rwa [show j - 2 + ((2 : ℕ) : ℤ) = j by push_cast; ring] at this
    have h0 : (env "f" * t) ^ (j - 1 - 1) = (env "f" * t) ^ (j - 2) := by
      rw [show j - 1 - 1 = j - 2 by ring]
    have h3 : (env "f" * t) ^ (j - 1) = (env "f" * t) ^ (j - 2) * (env "f" * t) := by
      rw [h1, pow_one]
    rw [h0, h2, h3, zpow_add_one₀ hD0]
    have hjr : ((j : ℤ) : ℝ) = env "m" := hm.symm
    have hj1r : ((j - 1 : ℤ) : ℝ) = env "m" - 1 := by rw [hm]; push_cast; ring
    have hk1r : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hjr, hj1r, hk1r]
    have hD := Section07_03.one_sub_mul_sq_ne_zero hc1 hc2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    have hmv : env "m" = -2 * env "q" - 2 := by linear_combination hmq
    generalize (env "f" * t) ^ (j - 2) = P
    generalize (env "d" + env "e" * t ^ 2) ^ k = Q
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [hdenD, he']
    field_simp
    rw [hmv]
    ring

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.conditions rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.body
    rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.result rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopyNondegenerate.integrals
  exact rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #87: lowering `m` by 2 and raising `q` by 1. -/
theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy_holds_complex : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy_holds_real : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy_holds_real_integer_exponents : rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.var "m") (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy, rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents
