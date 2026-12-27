module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_05_01_04.StatedRules001To024
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Secant
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem Section04_05_01_04.linear_csc_mul_conjugate_eq_cot_sq (a b z : ℝ) (ab : a^2=b^2) (hs : Real.sin z≠0) :
    (a+b*(Real.sin z)⁻¹)*(-a+b*(Real.sin z)⁻¹)=a^2*(Real.cot z)^2 := by
  rw [Real.cot_eq_cos_div_sin]
  field_simp
  linear_combination -ab - a^2 * (Real.sin_sq_add_cos_sq z)

theorem Section04_05_01_04.conjugate_power_exchange_identity (a e q u v : ℝ) (m n : ℤ)
    (he:e≠0) (hq:q≠0) (hv:v≠0) (h:u*v=a^2*q^2) :
    (a^(2*n)*e^(-2*n))*((e*q)^(m+2*n)*(v^n)⁻¹)=(e*q)^m*u^n := by
  have hn : v^n≠0 := zpow_ne_zero _ hv
  have hz : e*q≠0 := mul_ne_zero he hq
  have eq := congrArg (fun t:ℝ => t^n) h
  simp only [mul_zpow] at eq
  rw [zpow_add₀ hz,mul_zpow e q]
  rw [show -2*n=-(2*n) by ring,zpow_neg]
  simp only [zpow_mul, zpow_ofNat] at *
  field_simp
  simp only [mul_zpow]
  linear_combination (e^2)^n*eq.symm

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

def rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate : CalculusRule := { rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting with id := rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting.id ++ "Nondegenerate",conditions := [(.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.int (.var "n")), (.gt (.int 0) (.var "n"))] ++ [(.or (.gt (.int 0) (.var "m")) (.eq (.var "d") (.int 0))), (.or (.gt (.int 0) (.var "m")) (.ne (.app1 .cos (.var "c")) (.int 0))), (.or (.gt (.int 0) (.var "m")) (.or (.ne (.var "e") (.int 0)) (.ge (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 0))))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

set_option maxHeartbeats 850000 in
theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_real_integer_exponents : rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have H := source.self_of_nhds
    simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := source.self_of_nhds
    simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,hn] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have en := (intValue?_eq_some_iff _ _).1 hn
  have i2 : intValue? (2*env "n")=some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have im2 : intValue? (-(2*env "n"))=some (-(2*n)) := (intValue?_eq_some_iff _ _).2 (by rw [en];push_cast;ring)
  have is : intValue? (env "m"+2*env "n")=some (m+2*n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en];push_cast;ring)
  have h := gs _ (show rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting.conditions[0]! ∈ rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.conditions by simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate])
  have hneg := gs _ (show rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting.conditions[2]! ∈ rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.conditions by simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate])
  norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real] at h hneg
  have ab : env "a"^2=env "b"^2 := by linarith
  have nn : n<0 := by rw [en] at hneg;exact_mod_cast hneg
  have g0 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.eq (.var "d") (.int 0))) ∈ rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.conditions by simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at g0
  have g1 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.ne (.app1 .cos (.var "c")) (.int 0))) ∈ rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.conditions by simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at g1
  have g2 := gs _ (show (.or (.gt (.int 0) (.var "m")) (.or (.ne (.var "e") (.int 0)) (.ge (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "n"))) (.int 0)))) ∈ rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.conditions by simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at g2

  have g0' : m<0 ∨ env "d"=0 := by rw [em] at g0;exact_mod_cast g0
  have g1' : m<0 ∨ Real.cos (env "c")≠0 := by rw [em] at g1;exact_mod_cast g1
  let Z (z:ℝ) := env "c"+env "d"*z
  let Q (z:ℝ) := Real.cot (Z z)
  let U (z:ℝ) := env "a"+env "b"*(Real.sin (Z z))⁻¹
  let V (z:ℝ) := -(env "a")+env "b"*(Real.sin (Z z))⁻¹
  have pc (z:ℝ) (hs:Defined FieldInterpretation.real (Function.update env "x" z) rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting.body) :
      env "a"≠0 ∧ Real.sin (Z z)≠0 ∧ U z≠0 ∧ Q z≠0 ∧ V z≠0 ∧ (m+2*n<0 → env "e"≠0) := by
    norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,hn,hm,nn,RealFunctions.csc] at hs
    have sn : Real.sin (Z z)≠0 := by dsimp [Z];tauto
    have plus : U z≠0 := by simpa [U,Z] using (show env "a"+env "b"*(Real.sin (Z z))⁻¹≠0 by dsimp [Z];tauto)
    have ha : env "a"≠0 := by
      intro za
      rw [za] at ab
      have zb : env "b"=0 := by simpa using ab.symm
      simp [U,za,zb] at plus
    have q : Q z≠0 := by
      by_cases mm : m<0
      · dsimp [Q,Z];grind
      · have d := g0'.resolve_left mm
        have hc := g1'.resolve_left mm
        have hcos : Real.cos (Z z)≠0 := by simpa [Z,d] using hc
        simpa [Q,Real.cot_eq_cos_div_sin] using div_ne_zero hcos sn
    have prod := Section04_05_01_04.linear_csc_mul_conjugate_eq_cot_sq _ _ (Z z) ab sn
    have vv : V z≠0 := by
      intro zero
      change U z*V z=env "a"^2*(Q z)^2 at prod
      simp [zero,ha,q] at prod
    refine ⟨ha,sn,plus,q,vv,?_⟩
    intro k ze
    by_cases mm : m<0
    · simp [mm,ze] at hs
    · have hm0 : ¬env "m"<0 := by rw [em];exact_mod_cast mm
      have h := (g2.resolve_left hm0).resolve_left (by simpa using ze)
      rw [em,en] at h
      have hc : (0:ℝ) ≤ (m:ℝ)+2*(n:ℝ) := by rcases h with h | h <;> linarith
      exact (not_le_of_gt k) (by exact_mod_cast hc)
  have p := pc t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z hz
    obtain ⟨ha,sn,u,q,v,e⟩ := pc z hz
    dsimp [U,V,Q,Z] at *
    norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,Defined,eval,FieldInterpretation.real,hm,hn,i2,im2,is,nn,sn,RealFunctions.csc,v,zpow_ne_zero n v,q]
    exact e
  · filter_upwards with z
    norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,i2,im2,p.1]
    omega
  · have d := slopes _ (show rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting.integrals[0]! ∈ rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.integrals by simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate])
    norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,i2,im2,is,RealFunctions.csc] at d ⊢
    rw [←zpow_neg]
    apply (d.const_mul ((env "a")^(2*n)*(env "e")^(-(2*n)))).congr_deriv
    change _ = (env "e"*Q t)^m*(U t)^n
    by_cases e : env "e"≠0
    · simpa only [neg_mul] using Section04_05_01_04.conjugate_power_exchange_identity _ _ _ _ _ m n e p.2.2.2.1 p.2.2.2.2.1 (Section04_05_01_04.linear_csc_mul_conjugate_eq_cot_sq _ _ (Z t) ab p.2.1)
    · have e0 := not_ne_iff.mp e
      have mm : m ≠ 0 := by grind
      rw [e0]
      simp [zero_zpow _ mm,zero_zpow _ (show (2*n)≠0 by omega)]

theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_applies_somewhere_real_with_nonzero_integrand : ∃ env t, Toolkit.RuleAppliesAtWithNonzeroIntegrand FieldInterpretation.real rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate env t := by
  let env : String → ℝ := fun s => if s = "c" then Real.pi/4 else if s = "d" then 0 else if s = "m" then -1 else if s = "n" then -1 else 1
  have sq : (0:ℝ)<Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have sp : (0:ℝ)<1+Real.sqrt 2 := by positivity
  refine ⟨env,0,?_,?_,?_⟩
  · norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]
  · filter_upwards with z
    norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]
  · norm_num [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate,rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting,env,Condition.Holds,Defined,eval,FieldInterpretation.real,RealFunctions.csc,Real.cot_eq_cos_div_sin,Complex.I_sq,Complex.I_ne_zero,ne_of_gt sq,ne_of_gt sp]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.4 #8: rewriting as the same integral. -/
theorem rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated.conditions
      rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated.body rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated.result
      rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated_holds_real : rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated_holds_complex : rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule008CotPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_04Rule003CotPowerTimesLinearInCscReductionListCopy
  _root_.OSR.Rubi.rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.1.4 #10: rewriting as another integral. -/
theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.conditions
      rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.body
      rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.result rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hz, ⟨k, hk⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn .cot (c + d * x)) m := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn .csc (c + d * x)) k := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (c + d * x) := by tauto
  have e1 (x : 𝕜) (h : I.fnDefined .csc (c + d * x)) : (a + b * I.fn .csc (c + d * x)) *
      (-a + b * I.fn .csc (c + d * x)) = (a * I.fn .cot (c + d * x)) ^ 2 := by
    linear_combination b ^ 2 * cscr _ h - (1 + I.fn .cot (c + d * x) ^ 2) * hz
  have h20 := K.ne_zero _ _ hb2.self_of_nhds
  have h10 := K.ne_zero _ _ hb1.self_of_nhds
  have he0 := left_ne_zero_of_mul h10
  have hC0 := right_ne_zero_of_mul h10
  have ha0 : a ≠ 0 := by
    rintro rfl
    have hb0 : b = 0 := by simpa using hz
    exact h20 (by simp [hb0])
  have hb4 : ∀ᶠ x in 𝓝 t, -a + b * I.fn .csc (c + d * x) ≠ 0 :=
    (hb1.and hb3).mono fun x h => right_ne_zero_of_mul (a := a + b * I.fn .csc (c + d * x)) (by
      rw [e1 x h.2]
      exact pow_ne_zero 2 (mul_ne_zero ha0 (right_ne_zero_of_mul (K.ne_zero _ _ h.1))))
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have e3 : -((2 : 𝕜) * k) = ((-(2 * k) : ℤ) : 𝕜) := by push_cast; ring
  rw [e3, e2]
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.fn .cot (c + d * x)) (m + (2 * k : ℤ)) :=
    hb1.mono fun x h => K.defined_add_int _ h
  have hb6 : ∀ᶠ x in 𝓝 t, P.powDefined (-a + b * I.fn .csc (c + d * x)) k :=
    hb4.mono fun x h => K.int_defined _ _ h
  have hb7 : ∀ᶠ x in 𝓝 t, ¬P.pow (-a + b * I.fn .csc (c + d * x)) k = 0 ∨
      P.powDefined (P.pow (-a + b * I.fn .csc (c + d * x)) k) (-1) :=
    hb4.mono fun x h => Or.inl (by rw [K.pow_int]; exact zpow_ne_zero k h)
  refine ⟨by tauto, fun Φ h1 => ⟨⟨K.int_defined _ _ ha0, K.int_defined _ _ he0⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have h40 := hb4.self_of_nhds
  rw [K.pow_add_int _ _ _ h10, eq_div_of_mul_eq h40 (e1 t hb3.self_of_nhds)]
  simp only [K.pow_int, mul_zpow, div_zpow, zpow_neg, zpow_mul]
  norm_cast
  have h3 := zpow_ne_zero k h40
  have h4 := zpow_ne_zero k (pow_ne_zero 2 he0)
  field_simp
  simp only [mul_zpow]
  ring

theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_real : rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear

theorem rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_complex : rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_01_04Rule010CotPowerTimesPowerOfLinearInCscRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear

end

end OSR.Rubi
