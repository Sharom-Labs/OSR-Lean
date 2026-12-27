module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_00_03.StatedRules001To014
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions[2]! ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction])
  norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_05_01_01Rule020PowerOfLinearInCscReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions[2]! ∈ rubi04_05_01_01Rule020PowerOfLinearInCscReduction.conditions by simp [rubi04_05_01_01Rule020PowerOfLinearInCscReduction])
  norm_num [rubi04_05_01_01Rule020PowerOfLinearInCscReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate : CalculusRule := { rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting with
  id := rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.id ++ "Nondegenerate"
  conditions := [] ++ [(.ne (.var "a") (.int 0)), (.ne (.var "b") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.intValue_complex_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_real_integer_exponents : rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have guard0 := gs _ (show ((.ne (.var "a") (.int 0))) ∈ rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.conditions by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate])
  have guard1 := gs _ (show ((.ne (.var "b") (.int 0))) ∈ rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.conditions by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate])
  have q0 : intValue? (env "m"+(-1)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "n"+1) = some (n+1) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have q2 : intValue? (-env "m") = some (-m) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q3 : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hm,hn,q0,q1,q2,q3] at guard0
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real,hm,hn,q0,q1,q2,q3] at guard1
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    norm_num [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    norm_num [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,RealFunctions.sec,RealFunctions.csc] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.integrals[0]! ∈ rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.integrals by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate])
    norm_num [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,RealFunctions.sec,RealFunctions.csc] at slope ⊢
    let K := (env "a")^m*(env "a")^m*((env "b")^n*(env "b")^n)
    have localK (v:ℝ) (hv : Defined .real (Function.update env "x" v) rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.body) :
        env "a"^2*(env "b"^2)⁻¹*(env "a"*(Real.cos (env "e"+env "f"*v))⁻¹)^(m+ -1)*
          (env "b"*(Real.sin (env "e"+env "f"*v))⁻¹)^(n+1)*(env "a"*Real.cos (env "e"+env "f"*v))^(m+ -1)*
          (env "b"*Real.sin (env "e"+env "f"*v))^(n+1)=K := by
      norm_num [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting,Defined,eval,FieldInterpretation.real,hm,hn] at hv
      have hc : Real.cos (env "e"+env "f"*v) ≠ 0 := by tauto
      have hs : Real.sin (env "e"+env "f"*v) ≠ 0 := by tauto
      dsimp [K]
      simp only [mul_zpow,inv_zpow,zpow_add₀ guard0,zpow_add₀ guard1,zpow_one,zpow_neg_one]
      field_simp [zpow_ne_zero _ hc,zpow_ne_zero _ hs,guard0,guard1]
    apply ((slope.const_mul K).congr_deriv ?_).congr_of_eventuallyEq
    · filter_upwards [source] with v hv
      rw [localK v hv]
    · dsimp [K]
      simp only [mul_zpow,inv_zpow,mul_inv_rev,inv_inv]
      field_simp [zpow_ne_zero _ guard0,zpow_ne_zero _ guard1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_01_00_03.real_pow_neg (u p : ℝ) (h : PowerExtension.real.powDefined u p) :
    PowerExtension.real.pow u p ≠ 0 ∧ PowerExtension.real.pow u (-p) = (PowerExtension.real.pow u p)⁻¹ ∧
      PowerExtension.real.powDefined u (-p) := by
  change u ^ p ≠ 0 ∧ u ^ (-p) = (u ^ p)⁻¹ ∧ _
  rcases h with h | ⟨h, k, rfl⟩
  · exact ⟨(Real.rpow_pos_of_pos h p).ne', Real.rpow_neg h.le p, Or.inl h⟩
  · rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, zpow_neg]
    exact ⟨zpow_ne_zero k h, rfl, Or.inr ⟨h, -k, rfl⟩⟩

theorem Section04_01_00_03.real_powDefined_mul_of_mul_inv (a c p : ℝ) (h : PowerExtension.real.powDefined (a * c⁻¹) p) :
    PowerExtension.real.powDefined (a * c) p := by
  rcases h with h | ⟨h, k, rfl⟩
  · left
    have hc : c ≠ 0 := by rintro rfl; simp at h
    have : a * c = a * c⁻¹ * c ^ 2 := by field_simp
    rw [this]; positivity
  · exact Or.inr ⟨mul_ne_zero (left_ne_zero_of_mul h) (inv_eq_zero.not.1
      (right_ne_zero_of_mul h)), k, rfl⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_00_03Rule010CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule007CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule008CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule009CscPowerTimesSecPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.0.3 #14: rewriting as another integral. -/
theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (neg : ∀ u p, P.powDefined u p →
      P.pow u p ≠ 0 ∧ P.pow u (-p) = (P.pow u p)⁻¹ ∧ P.powDefined u (-p))
    (flip : ∀ a c p, P.powDefined (a * c⁻¹) p → P.powDefined (a * c) p) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.conditions
      rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.body
      rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.result rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨ha, hb⟩ := hcs
  obtain ⟨⟨hd1, hb1⟩, hd2, hb2⟩ := hF
  have hb3 := hb1.mono fun x h => flip _ _ _ (tri.2.1 _ ▸ h)
  have hb4 := hb2.mono fun x h => flip _ _ _ (tri.2.2.1 _ ▸ h)
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨⟨hb3.mono fun x h => ?_, hb4.mono fun x h => ?_⟩, fun Φ h1 =>
    ⟨⟨⟨⟨⟨Or.inl (pow_ne_zero 2 hb), hd1, hb1m⟩, hd2, hb2p⟩, hb3m⟩, hb4p⟩, ?_⟩⟩
  · exact (neg _ _ h).2.2
  · exact (neg _ _ h).2.2
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 := right_ne_zero_of_mul hb30
  have hs0 := right_ne_zero_of_mul hb40
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  have hcs' := Toolkit.hasDerivAt_fieldInterpretation_csc_linear trig tri.2.2.1 e f t hs0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn .sec (e + f * v))
      hb1m.self_of_nhds (hse.const_mul _)).const_mul _).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.fn .csc (e + f * v))
      hb2p.self_of_nhds (hcs'.const_mul _))).mul
    (K.hasDerivAt_comp_div (f := fun v => a * I.cos (e + f * v))
      hb3m.self_of_nhds (hc.const_mul _))).mul
    (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v))
      hb4p.self_of_nhds (hs.const_mul _))).mul h1 |>.congr_deriv ?_
  simp only [Pi.mul_apply]
  obtain ⟨hV, hV', -⟩ := neg _ _ hb3.self_of_nhds
  obtain ⟨hW, hW', -⟩ := neg _ _ hb4.self_of_nhds
  rw [hV', hW', K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_one _ hb30,
    K.pow_add_one _ hb40]
  generalize P.pow (a * I.cos (e + f * t)) m = V at *
  generalize P.pow (b * I.sin (e + f * t)) n = W at *
  generalize P.pow (a * I.fn .sec (e + f * t)) m = U
  generalize P.pow (b * I.fn .csc (e + f * t)) n = T
  simp only [tri.2.1, tri.2.2.1]
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  field_simp
  ring

theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_real : rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Section04_01_00_03.real_pow_neg
    Section04_01_00_03.real_powDefined_mul_of_mul_inv

/-- #14 fails over `ℂ`: at `a = i`, `b = 1`, `m = 1/2`, `n = 0` and `cos (e + f x) = i`, the base
`a sec` is `1`, but `a cos` is `-1`, on the branch cut. -/
theorem rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_not_holds_complex :
    ¬rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  obtain ⟨z, hz⟩ := Complex.cos_surjective Complex.I
  have hsin : Complex.sin z ≠ 0 := by
    intro h0
    have := Complex.sin_sq_add_cos_sq z
    rw [h0, hz, Complex.I_sq] at this
    norm_num at this
  let env : String → ℂ := fun s => if s = "a" then Complex.I else if s = "e" then z else
    if s = "m" then 2⁻¹ else if s = "n" then 0 else 1
  have hcs : ∀ c ∈ rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex,
      env]
  have hc : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.cos (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simpa using hsin)
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.I * ComplexFunctions.sec (z + v) ∈ Complex.slitPlane := by
    have hcont : ContinuousAt (fun v => Complex.I * (1 / Complex.cos (z + v))) 0 :=
      continuousAt_const.mul (continuousAt_const.div (by fun_prop) (by simp [hz]))
    exact hcont.eventually_mem (Complex.isOpen_slitPlane.mem_nhds (by simp [hz]))
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate.body := by
    simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨⟨hc, hb.mono fun _ h => Or.inl h⟩, hs, hs.mono fun _ h => Or.inr
      ⟨by simpa [ComplexFunctions.csc] using h,
      0, by simp⟩⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update, hz] at hI
  obtain ⟨k, hk⟩ := hI.1.resolve_left (by simp [Complex.mem_slitPlane_iff])
  exact Toolkit.complex_half_ne_intCast (-k) (by push_cast; rw [← hk]; ring)

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting_holds_real : rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting, rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate]) (by simp)
    rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting_holds_real_integer_exponents : rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate) rfl []
    (by simp [rubi04_01_00_03Rule014SecPowerTimesCscPowerRewriting, rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate]) (by simp)
    rubi04_01_00_03Rule014SecPowerTimesCscPowerRewritingNondegenerate_holds_real_integer_exponents
