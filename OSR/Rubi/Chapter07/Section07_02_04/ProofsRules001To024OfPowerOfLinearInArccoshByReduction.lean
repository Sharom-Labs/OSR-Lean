module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
public import OSR.Toolkit.InverseHyperbolicCosine
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter07.Section07_02_04.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.ReductionScale

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "unpack" : tactic => `(tactic| first | tauto | grind)
local syntax "simplifyOnly" simpArgs : tactic
macro_rules
  | `(tactic| simplifyOnly [$xs,*]) => `(tactic| simp only [$xs,*])

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_not_holds_real_integer_exponents : ¬ rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.result rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleWithMNegativeTwo true true) 2 Toolkit.arccosh_over_x_reduction_nonvacuous_at_sample.1 Toolkit.arccosh_over_x_reduction_nonvacuous_at_sample.2.1
  exact ⟨rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals[0]!, by simp [rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction],Toolkit.false_of_arccosh_log_weight_residual_defined _ Toolkit.arccosh_over_x_reduction_nonvacuous_at_sample.1 2⟩

end

section
open Filter Topology

theorem Section07_02_04.one_lt_mul_of_eventually_one_le_mul (c t:ℝ) (h:∀ᶠ z in 𝓝 t,1≤c*z) : 1<c*t := by
  have hc : c≠0 := by intro z;have := h.self_of_nhds;simp [z] at this;linarith
  let e := Homeomorph.mulLeft₀ c hc
  have hs : e ⁻¹' Set.Ici 1 ∈ 𝓝 t := h
  have ht:=mem_interior_iff_mem_nhds.mpr hs
  rw [←e.preimage_interior,interior_Ici] at ht
  exact ht

theorem Section07_02_04.sqrt_one_add_mul_sqrt_neg_one_add (y:ℝ) (hy:1<y) : Real.sqrt (1+y)*Real.sqrt (-1+y) = Real.sqrt (-1+y^2) := by
  rw [←Real.sqrt_mul (by linarith : 0≤1+y)]
  congr 1
  ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.result rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions[0]! ∈ rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions by simp [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction])
  have g1:=gs _ (show rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions[1]! ∈ rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions by simp [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction])
  have g2:=gs _ (show rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions[2]! ∈ rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions by simp [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction])
  norm_num [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq_some_iff _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=(-env "d")*((env "c")^2) := by linarith
  have bound := Section07_02_04.one_lt_mul_of_eventually_one_le_mul (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,hm,hn] at hz
    tauto)
  have chart:∀ᶠ z in 𝓝 t,1<env "c"*z :=
    (continuousAt_const (y:=(1:ℝ))).eventually_lt ((continuous_const.mul continuous_id).continuousAt) bound
  have pos : 0<(-1)+((env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith:0<env "c"*t-1) (by linarith:0<env "c"*t+1)]
  have hs:=source.self_of_nhds
  norm_num [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤ -env "d" := by
    have H:0≤(-env "d")*((-1)+((env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt (-1) (env "d") (-env "d") ((env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt ((-1)+((env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arcosh (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>(-1)+((env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<(-1)+((env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arcosh (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arcosh bound).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    rw [show -1 + env "c" ^ 2 * t ^ 2 = env "c" ^ 2 * t ^ 2 + -1 by ring]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arcosh (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arcosh (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have split (z:ℝ) (hz:1<env "c"*z) : Real.sqrt (1+env "c"*z)*Real.sqrt (-1+env "c"*z)=R z := by
    rw [Section07_02_04.sqrt_one_add_mul_sqrt_neg_one_add _ hz];dsimp [R];rw [mul_pow]
  have splitInv (z:ℝ) (hz:1<env "c"*z) : (Real.sqrt (-1+env "c"*z))⁻¹*(Real.sqrt (1+env "c"*z))⁻¹=(R z)⁻¹ := by
    simpa only [mul_inv_rev] using congrArg (fun u:ℝ=>u⁻¹) (split z hz)
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source,chart] with z good hz hz1
    have cp : 0<1+env "c"*z := by linarith
    have cm : 0< -1+env "c"*z := by linarith
    have cp1:1 < |env "c"*z| := lt_of_lt_of_le hz1 (le_abs_self _)
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega

    rcases hl with rfl | rfl <;> norm_num [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf,cp.le,cp.ne',cm.le,cm.ne',cp1.le,(Real.sqrt_pos.mpr cp).ne',(Real.sqrt_pos.mpr cm).ne'] at hz ⊢ <;> grind
  · filter_upwards [reg,source,chart] with z good hz hz1
    have cp : 0<1+env "c"*z := by linarith
    have cm : 0< -1+env "c"*z := by linarith
    have cp1:1 < |env "c"*z| := lt_of_lt_of_le hz1 (le_abs_self _)
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega

    norm_num [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf,cp.le,cp.ne',cm.le,cm.ne',cp1.le,(Real.sqrt_pos.mpr cp).ne',(Real.sqrt_pos.mpr cm).ne'] at hz ⊢;grind
  · have sr:=slopes _ (show rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.integrals[0]!∈rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.integrals by simp [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction])
    have ss:=slopes _ (show rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.integrals[1]!∈rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.integrals by simp [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction])
    norm_num [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,hm1,hm2,assignmentWithIntegralValues] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arcosh (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      rw [splitInv t bound];dsimp [R]
      simp only [neg_mul,div_eq_mul_inv]
    have result := Toolkit.hasDerivAt_monomial_mul_sqrt_mul_power_recurrence R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (-env "d")) ((env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arcosh (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (Toolkit.hasDerivAt_sqrt_const_add_mul_sq _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg,chart] with z hz hz1
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    rw [splitInv z hz1];dsimp [R]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt ((-1) + (env "c")^2*z^2)=S at nz ⊢
    field_simp [nz,hf,hcM]

end

section
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate` used for other variants. -/
def rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy with
    result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "p"))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))] }

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "coeffGuard" : tactic => `(tactic| (repeat' apply And.intro) <;> underGuard)
local macro "reduceDerivative" : tactic =>
  `(tactic| simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right, Pi.mul_apply])
local macro "nearGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega |
    (intro hh; first | assumption | (exfalso; omega)) | (solve | linarith) | skip)
local macro "hyperGuard" : tactic =>
  `(tactic| first | assumption | omega | positivity | (intro hh; exfalso; omega) |
    (solve | tauto) | (solve | linarith) | grind -ring (ematch := 0))

set_option maxHeartbeats 1600000 in
theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reduction_holds_real_of_hasDerivAt rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result) ((rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.integrals[0]!).2)
    (leftFactorOfRightSummandOrOne rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g3
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g1
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = (-env "d")*(1+env "c"*t)*(-1+env "c"*t) := by rw [he]; ring
  have hw := hF.self_of_nhds
  invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have hc : env "c" ≠ 0 := by intro hz; rw [hz] at he; simp at he; tauto
  have hd : env "d" ≠ 0 := by intro hz; simp [hz] at he; tauto
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en]
    have hq := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t) (kp+1) (by intro hj; exact domq (by omega))
    have hv := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero hdV kn (by omega)
    apply ((hq.mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq]
    rw [zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [fact]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (-env "d")^kp=D
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    rw [he]
    ring_nf
    simp only [sq1,sq2]
    ring

end

section
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate` used for other variants. -/
def rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy with
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e1")) (.var "e2")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "n")) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "p") (.int 1))) (.int (-1)))) (.pow (.var "d1") (.var "p"))) (.pow (.app2 .mul (.int (-1)) (.var "d2")) (.var "p"))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))] }

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "coeffGuard" : tactic => `(tactic| (repeat' apply And.intro) <;> underGuard)
local macro "reduceDerivative" : tactic =>
  `(tactic| simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right, Pi.mul_apply])
local macro "nearGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega |
    (intro hh; first | assumption | (exfalso; omega)) | (solve | linarith) | skip)
local macro "hyperGuard" : tactic =>
  `(tactic| first | assumption | omega | positivity | (intro hh; exfalso; omega) |
    (solve | tauto) | (solve | linarith) | grind -ring (ematch := 0))

set_option maxHeartbeats 1600000 in
theorem rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reduction_holds_real_of_hasDerivAt rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result) ((rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.integrals[0]!).2)
    (leftFactorOfRightSummandOrOne rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, ep, en] at g4
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g2
  have fact1 : (env "d1"+env "e1"*t)=env "d1"*(1+env "c"*t) := by rw [g0]; ring
  have fact2 : (env "d2"+env "e2"*t)=(-env "d2")*(-1+env "c"*t) := by rw [g1]; ring
  have hw := hF.self_of_nhds
  invSimp [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq1 : kp<0 → (env "d1"+env "e1"*t) ≠ 0 := by assumption
  have domq2 : kp<0 → (env "d2"+env "e2"*t) ≠ 0 := by assumption
  have h1ne : env "d1" ≠ 0 := by intro hz; simp [hz] at g0; tauto
  have h2ne : env "d2" ≠ 0 := by intro hz; simp [hz] at g1; tauto
  have hc : env "c" ≠ 0 := by intro hz; simp [hz] at g0; tauto
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn1 : kp<0 → (env "d1"+env "e1"*w) ≠0 := by assumption
    have qs1 : kp+1<0 → (env "d1"+env "e1"*w) ≠0 := fun hh => qn1 (by omega)
    have qn2 : kp<0 → (env "d2"+env "e2"*w) ≠0 := by assumption
    have qs2 : kp+1<0 → (env "d2"+env "e2"*w) ≠0 := fun hh => qn2 (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, ep, en]
    have hq1 := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_linear (env "d1") (env "e1") t) (kp+1) (by intro hj; exact domq1 (by omega))
    have hq2 := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_linear (env "d2") (env "e2") t) (kp+1) (by intro hj; exact domq2 (by omega))
    have hv := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero hdV kn (by omega)
    apply (((hq1.mul hq2).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq1]
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq2]
    rw [zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [fact1,fact2]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (env "d1")^kp=D1
    generalize (-env "d2")^kp=D2
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    simp only [g0,g1]
    ring_nf
    simp only [sq1,sq2]
    ring

end

section
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate` used for other variants. -/
def rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy with
    result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.var "d") (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.app2 .mul (.int (-1)) (.var "d")) (.var "p"))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))] }

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "coeffGuard" : tactic => `(tactic| (repeat' apply And.intro) <;> underGuard)
local macro "reduceDerivative" : tactic =>
  `(tactic| simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right, Pi.mul_apply])
local macro "nearGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega |
    (intro hh; first | assumption | (exfalso; omega)) | (solve | linarith) | skip)
local macro "hyperGuard" : tactic =>
  `(tactic| first | assumption | omega | positivity | (intro hh; exfalso; omega) |
    (solve | tauto) | (solve | linarith) | grind -ring (ematch := 0))

set_option maxHeartbeats 1600000 in
theorem rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine reduction_holds_real_of_hasDerivAt rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result) ((rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.integrals[0]!).2)
    (leftFactorOfRightSummandOrOne rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result) (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g4
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g1
  have he : env "e" = -((env "c")^2*env "d") := by linarith only [g0]
  have fact : (env "d"+env "e"*t^2) = (-env "d")*(1+env "c"*t)*(-1+env "c"*t) := by rw [he]; ring
  have rel : (km:ℝ) = -2*(kp:ℝ)-3 := by linarith only [g2]
  have hw := hF.self_of_nhds
  invSimp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq : kp<0 → (env "d"+env "e"*t^2) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  refine ⟨?_, ?_, ?_⟩
  · invSimp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn : kp<0 → (env "d"+env "e"*w^2) ≠0 := by assumption
    have qs : kp+1<0 → (env "d"+env "e"*w^2) ≠0 := fun hh => qn (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    have hq := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t) (kp+1) (by intro hj; exact domq (by omega))
    have hv := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero hdV kn (by omega)
    have hz := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (hasDerivAt_real_const_mul_id (env "f") t) (km+1) (by intro hj; exact domz (by omega))
    apply (((hz.mul hq).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq]
    rw [zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [real_zpow_add_one_of_neg_imp_ne_zero domz]
    rw [fact]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (env "f"*t)^km=M
    generalize (-env "d")^kp=D
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    rw [he]
    rw [rel]
    ring_nf
    simp only [sq1,sq2]
    ring

end

section
open OSR OSR.Calculus

/-- Not the exported rule: an adjusted form of `rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate` used for other variants. -/
def rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy with
    result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "d1") (.var "d2")) (.var "f")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.pow (.app2 .mul (.pow (.var "f") (.int 2)) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.app2 .mul (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.pow (.var "d1") (.var "p"))) (.pow (.app2 .mul (.int (-1)) (.var "d2")) (.var "p"))) (.var "I2")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))),
      ("I2", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.app2 .mul (.pow (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.var "p")) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))))] }

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "invSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| invSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "underGuard" : tactic =>
  `(tactic| first | assumption | omega | (intro h; exfalso; omega) |
    (solve | positivity) | grind -ring (ematch := 0))
attribute [local simp] _root_.OSR.Toolkit.intValue_real_intCast _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_neg_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_one_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_add_two_add_neg_one
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_two_add_neg_one
local macro "coeffGuard" : tactic => `(tactic| (repeat' apply And.intro) <;> underGuard)
local macro "reduceDerivative" : tactic =>
  `(tactic| simp only [Int.cast_add, Int.cast_one, add_sub_cancel_right, Pi.mul_apply])
local macro "nearGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega |
    (intro hh; first | assumption | (exfalso; omega)) | (solve | linarith) | skip)
local macro "hyperGuard" : tactic =>
  `(tactic| first | assumption | omega | positivity | (intro hh; exfalso; omega) |
    (solve | tauto) | (solve | linarith) | grind -ring (ematch := 0))

set_option maxHeartbeats 1600000 in
theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.Holds .real := by
  refine two_integral_reduction_holds_real_of_hasDerivAt rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.body (leftSummandOrSelf (leftSummandOrSelf rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result)) ((rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.integrals[0]!).2)
    ((rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.integrals[1]!).2) (leftFactorOfRightSummandOrOne (leftSummandOrSelf rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result)) (leftFactorOfRightSummandOrOne rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.result)
    (by decide) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | km
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _ | kp
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _ | kn
  · have hh := hF.self_of_nhds
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ List.mem_cons_self
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g0
  have g1 := hcs _ (List.mem_cons_of_mem _ List.mem_cons_self)
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g1
  have g2 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g2
  have g3 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g3
  have g4 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g4
  have g5 := hcs _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  invSimp [Condition.Holds, Defined, eval, FieldInterpretation.real, em, ep, en] at g5
  have hct := Toolkit.one_lt_mul_of_eventually_one_le (c:=env "c") (t:=t) (by
    filter_upwards [hF] with w hw
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw
    clear * - hw
    tauto)
  have hctNear : ∀ᶠ w in 𝓝 t, 1 < env "c"*w :=
    ((continuous_const.mul continuous_id).continuousAt.tendsto).eventually (lt_mem_nhds hct)
  have hplus : 0 < (1+env "c"*t) := by linarith
  have hminus : 0 < (-1+env "c"*t) := by linarith
  have hrs := (Real.sqrt_pos.mpr hplus).ne'
  have hrt := (Real.sqrt_pos.mpr hminus).ne'
  have sq1 := Real.sq_sqrt hplus.le
  have sq2 := Real.sq_sqrt hminus.le
  have hdV := hasDerivAt_const_add_mul_arcosh (a:=env "a") (b:=env "b") hct
  have hnpos : 0 < kn := by exact_mod_cast g2
  have fact1 : (env "d1"+env "e1"*t)=env "d1"*(1+env "c"*t) := by rw [g0]; ring
  have fact2 : (env "d2"+env "e2"*t)=(-env "d2")*(-1+env "c"*t) := by rw [g1]; ring
  have hmneg : km < -1 := by exact_mod_cast g4
  have hw := hF.self_of_nhds
  invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have domq1 : kp<0 → (env "d1"+env "e1"*t) ≠ 0 := by assumption
  have domq2 : kp<0 → (env "d2"+env "e2"*t) ≠ 0 := by assumption
  have domz : km<0 → (env "f"*t) ≠ 0 := by intro hm; simp only [ne_eq,mul_eq_zero,not_or]; tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    all_goals coeffGuard
  · invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    all_goals coeffGuard
  · filter_upwards [hF, hctNear] with w hw hctw
    invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have sp : 0 < 1+env "c"*w := by linarith only [hctw]
    have sn : 0 < -1+env "c"*w := by linarith only [hctw]
    have hpne := sp.ne'
    have hnne := sn.ne'
    have hpl := sp.le
    have hmn := sn.le
    have qn1 : kp<0 → (env "d1"+env "e1"*w) ≠0 := by assumption
    have qs1 : kp+1<0 → (env "d1"+env "e1"*w) ≠0 := fun hh => qn1 (by omega)
    have qn2 : kp<0 → (env "d2"+env "e2"*w) ≠0 := by assumption
    have qs2 : kp+1<0 → (env "d2"+env "e2"*w) ≠0 := fun hh => qn2 (by omega)
    have fm : km<0 → env "f"≠0 ∧ w≠0 := by assumption
    have fmone : km+1<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    have fmtwo : km+2<0 → env "f"≠0 ∧ w≠0 := fun hh => fm (by omega)
    clear hF hcs
    nearGuard
  · invSimp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, Defined, FieldInterpretation.real, em, ep, en]
    have hq1 := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_linear (env "d1") (env "e1") t) (kp+1) (by intro hj; exact domq1 (by omega))
    have hq2 := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (Toolkit.hasDerivAt_real_linear (env "d2") (env "e2") t) (kp+1) (by intro hj; exact domq2 (by omega))
    have hv := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero hdV kn (by omega)
    have hz := hasDerivAt_real_zpow_comp_of_neg_imp_ne_zero (hasDerivAt_real_const_mul_id (env "f") t) (km+1) (by intro hj; exact domz (by omega))
    apply ((((hz.mul hq1).mul hq2).mul hv).mul_const _).congr_deriv
    reduceDerivative
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq1]
    rw [real_zpow_add_one_of_neg_imp_ne_zero domq2]
    rw [zpow_eq_zpow_pred_mul_self (x:=(env "a"+env "b"*Real.arcosh (env "c"*t))) (k:=kn) (by omega)]
    rw [real_zpow_add_one_of_neg_imp_ne_zero domz]
    rw [show km+(2:ℤ)=(km+1)+1 by omega, real_zpow_add_one_of_neg_imp_ne_zero (x:=(env "f"*t)) (m:=km+1) (by intro hh; exact domz (by omega)), real_zpow_add_one_of_neg_imp_ne_zero domz]
    rw [fact1,fact2]
    simp only [mul_zpow]
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))^(kn-1)=U
    generalize (env "a"+env "b"*Real.arcosh (env "c"*t))=V
    generalize (1+env "c"*t)^kp=P
    generalize (-1+env "c"*t)^kp=N
    generalize (env "f"*t)^km=M
    generalize (env "d1")^kp=D1
    generalize (-env "d2")^kp=D2
    generalize Real.sqrt (1+env "c"*t)=R at hrs sq1 ⊢
    generalize Real.sqrt (-1+env "c"*t)=S at hrt sq2 ⊢
    field_simp [*]
    simp only [g0,g1]
    ring_nf
    simp only [sq1,sq2]
    ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "envNorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| envNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local macro "sampleBounds" : tactic => `(tactic| (repeat' apply And.intro) <;> first | positivity | linarith | nlinarith)

/-- `rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate`, stated through its shared definition. -/
def rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule := rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy

/-- counterexample: Residual I1 uses a non-integer exponent at an admissible input. -/
theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  show ¬ rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.Holds .real
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.conditions rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.body rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.result rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.integrals
  have w := rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real
  apply not_reductionHolds_of_residual_integrand_undefined _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]

/-- `rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate`, stated through its shared definition. -/
def rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule := rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy

/-- counterexample: Residual I1 uses a non-integer exponent at an admissible input. -/
theorem rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  show ¬ rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.Holds .real
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.conditions rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.body rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.result rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.integrals
  have w := rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real
  apply not_reductionHolds_of_residual_integrand_undefined _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]

/-- `rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate`, stated through its shared definition. -/
def rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule := rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy

/-- counterexample: Residual I1 uses a non-integer exponent at an admissible input. -/
theorem rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  show ¬ rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.Holds .real
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.conditions rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.body rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.result rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy.integrals
  have w := rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real
  apply not_reductionHolds_of_residual_integrand_undefined _ _ w.1 w.2
  refine ⟨_, List.mem_cons_self, ?_⟩
  envNorm [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]

/-- `rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate`, stated through its shared definition. -/
def rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate : CalculusRule := rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy

/-- counterexample: Residual I2 uses a non-integer exponent at an admissible input. -/
theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate_not_holds_real_integer_exponents : ¬ rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate.Holds .real := by
  show ¬ rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.Holds .real
  show ¬ ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.conditions rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.body rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.result rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy.integrals
  have w := rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy_applies_somewhere_real
  apply not_reductionHolds_of_residual_integrand_undefined _ _ w.1 w.2
  refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
  envNorm [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section07_01_04.inverseHyperbolicSampleAssignment]

end

section
open OSR OSR.Calculus

/-- Corrected variant of `integration.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected : CalculusRule := { rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected"
  provenance := { rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real_integer_exponents : rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.Holds .real := rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

/-- Corrected variant of `integration.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected : CalculusRule := { rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected"
  provenance := { rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real_integer_exponents : rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.Holds .real := rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

/-- Corrected variant of `integration.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected : CalculusRule := { rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected"
  provenance := { rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real_integer_exponents : rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.Holds .real := rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

/-- Corrected variant of `integration.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerate` (the residual integral is restated so that it is defined wherever the integrand is: a fractional power is replaced by a square root and a constant factor moves into the coefficient). -/
def rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected : CalculusRule := { rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate with
  id := "integration.rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected"
  provenance := { rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate.provenance with method := .derived } }

theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real_integer_exponents : rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.Holds .real := rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate_holds_real_integer_exponents

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real_integer_exponents : rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, hk_p] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, hk_p, hk_n] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, hk_p, hk_n, hk_m] at h
  have heq : env "d2" * env "e1" + env "d1" * env "e2" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)) (by simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting])
    simpa [Condition.Holds, Defined, eval] using h
  have hprod : ∀ w : ℝ, (env "d1" + env "e1" * w) * (env "d2" + env "e2" * w) = env "d1" * env "d2" + env "e1" * env "e2" * w ^ 2 := by
    intro w; linear_combination w * heq
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, FieldInterpretation.real, i2, hk_p, hk_n, hk_m] at hw ⊢
    have hp := hprod w
    have key : ∀ k : ℤ, (k < 0 → ¬env "d1" + env "e1" * w = 0) → (k < 0 → ¬env "d2" + env "e2" * w = 0) →
        (k < 0 → ¬env "d1" * env "d2" + env "e1" * env "e2" * w ^ 2 = 0) := by
      intro k h1 h2 hk h0; rw [← hp] at h0
      rcases mul_eq_zero.1 h0 with h | h
      · exact h1 hk h
      · exact h2 hk h
    have := key kp
    tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, Defined, eval, assignmentWithIntegralValues]
  · simp only [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals.map (·.1)) Φ "x" w) rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result) = Φ "I1" := by
      funext w; simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, eval, assignmentWithIntegralValues]
    rw [hfun]
    refine hΦ.congr_deriv ?_
    simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, eval, FieldInterpretation.real, i2, hk_p, hk_n, hk_m]
    first
      | exact Or.inl trivial
      | (left; rw [mul_assoc ((env "f" * t) ^ km), ← mul_zpow, hprod t])
      | (left; rw [← mul_zpow, hprod t])
      | (left; congr 1; linear_combination (-t) * heq)
      | (left; congr 1; linear_combination t * heq)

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

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.4 #1: rewriting as another integral. -/
theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.conditions
      rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.body rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.result
      rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, hi1⟩ := hcs
  have hbdn := chc.eventually_sqrt_factors_defined_ne_zero ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr7.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds
  have hqe (x : 𝕜) : d1 * d2 + e1 * e2 * x ^ 2 = (d1 + e1 * x) * (d2 + e2 * x) := by
    linear_combination -x * he1
  obtain ⟨k, hk⟩ : ∃ k : ℤ, p = k := hi1.imp fun k hk => (I.toInt?_eq _ _).1 hk
  have hqd : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * x ^ 2) p :=
    (hbb.and hbc).mono fun x ⟨h1, h2⟩ => by
      rw [hqe]
      exact K.defined_of_toInt?_of_ne_zero (mul_ne_zero (K.ne_zero _ _ h1) (K.ne_zero _ _ h2)) hi1
  have hqp : P.pow (d1 * d2 + e1 * e2 * t ^ 2) p = P.pow (d1 + e1 * t) p * P.pow (d2 + e2 * t) p :=
    by
    rw [hqe, hk, K.pow_int, K.pow_int, K.pow_int, mul_zpow]
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd
  rw [hqp]
  ring

theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_real : rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .real :=
  rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real

theorem rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_complex : rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting.HoldsForAllExponents .complex :=
  rubi07_02_04Rule001XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex

/-- 7.2.4 #3: lowering `n` by 1. -/
theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.conditions
      rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.body rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.result
      rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected, rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate,
    rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hn1, hn2, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hbw7 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbbr3.and hbbs3).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw70 := K.ne_zero _ _ hbw7.self_of_nhds
  have hbw8 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbbr5.and hbbs5).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw80 := K.ne_zero _ _ hbw8.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined (-d) p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow (-d) p * (P.pow (-1 + c * t) p * P.pow (1 + c * t) p) := by
    have h := hba.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = -d * ((-1 + c * t) * (1 + c * t)) by ring] at h ⊢
    exact rm.defined_and_pow_mul_mul _ _ _ _ hbbr3.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds))
      hbbr5.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)) h
  have hme := hrm.1
  have hg1 : ¬(-(c ^ 2 * d)) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  simp only [hrm.2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hbw7 hbw8 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W5 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W6 at *
  generalize P.pow (-d) p = W7 at *
  generalize hz1 : d + (-(c ^ 2 * d)) * t ^ 2 = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz8 : -1 + c * t = z8 at *
  generalize hz9 : 1 + c * t = z9 at *
  generalize hz10 : -d = z10 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz8 hz9 hz10
  have hsq : d + (-(c ^ 2 * d)) * t ^ 2 = -(d * (z2 ^ 2 * z3 ^ 2)) := by
    rw [hbbr32, hbbr52]
    ring
  have hd0 : d ≠ 0 := by grind
  rw [hsq]
  field_simp
  ring

theorem rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real : rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi07_02_04Rule003XTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real RootDefinedPowerLaws.real
    RootOfProductLaws.real StrictOrderLaws.real

/-- 7.2.4 #4: lowering `n` by 1. -/
theorem rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.conditions
      rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.body rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.result
      rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected, rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate,
    rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, ho1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hbcn := chc.eventually_sqrt_factors_defined_ne_zero ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds
  have hbw8 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbcr6.and hbcs6).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw80 := K.ne_zero _ _ hbw8.self_of_nhds
  have hbw9 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw90 := K.ne_zero _ _ hbw9.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d1 + c * d1 * x) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d2 + (-(c * d2)) * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm1 : P.powDefined d1 p ∧
      P.pow (d1 + c * d1 * t) p =
        P.pow d1 p * P.pow (1 + c * t) p := by
    have h := hba.self_of_nhds
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr6.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds)) h
  have hme1 := hrm1.1
  have hrm2 : P.powDefined (-d2) p ∧
      P.pow (d2 + (-(c * d2)) * t) p =
        P.pow (-d2) p * P.pow (-1 + c * t) p := by
    have h := hbb.self_of_nhds
    rw [show d2 + (-(c * d2)) * t = -d2 * (-1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)) h
  have hme2 := hrm2.1
  have hg1 : ¬(c * d1) = 0 := by grind
  have hg2 : ¬(-(c * d2)) = 0 := by grind
  have hg3 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d1 + c * d1 * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d2 + (-(c * d2)) * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbc.self_of_nhds hbcs4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d2 + (-(c * d2)) * t) (p + 1) = P.pow (d2 + (-(c * d2)) * t) p *
    (d2 + (-(c * d2)) * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d1 + c * d1 * t) (p + 1) = P.pow (d1 + c * d1 * t) p * (d1 + c * d1 * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  simp only [hrm1.2]
  simp only [hrm2.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 hbw8 hbw9 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) (p + 1) = W3 at *
  generalize P.pow (d1 + c * d1 * t) (p + 1) = W4 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W5 at *
  generalize P.pow (d1 + c * d1 * t) p = W6 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W7 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W8 at *
  generalize P.pow (-d2) p = W9 at *
  generalize P.pow d1 p = W10 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1
  have hd1' : d1 ≠ 0 := by grind
  have hd2' : d2 ≠ 0 := by grind
  have hs1 : 1 + (-(c * t)) ≠ 0 := fun h => hbcs4u0 (by linear_combination -h)
  field_simp
  grind

theorem rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real : rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi07_02_04Rule004XTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real RootDefinedPowerLaws.real
    RootOfProductLaws.real StrictOrderLaws.real

/-- 7.2.4 #6: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.conditions
      rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.body rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.result
      rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected, rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate,
    rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, he2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbcn := chc.eventually_sqrt_factors_defined_ne_zero ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds
  have hbw8 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbcr4.and hbcs4).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw80 := K.ne_zero _ _ hbw8.self_of_nhds
  have hbw9 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbcr6.and hbcs6).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw90 := K.ne_zero _ _ hbw9.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm : P.powDefined (-d) p ∧
      P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p =
        P.pow (-d) p * (P.pow (-1 + c * t) p * P.pow (1 + c * t) p) := by
    have h := hbb.self_of_nhds
    rw [show d + (-(c ^ 2 * d)) * t ^ 2 = -d * ((-1 + c * t) * (1 + c * t)) by ring] at h ⊢
    exact rm.defined_and_pow_mul_mul _ _ _ _ hbcr4.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds))
      hbcr6.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbcr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds)) h
  have hme := hrm.1
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbc.self_of_nhds hbcs4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  simp only [hrm.2]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 hbw8 hbw9 hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (p + 1) = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) p = W4 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W5 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W6 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W7 at *
  generalize P.pow (f * t) m = W8 at *
  generalize P.pow (-d) p = W9 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + (-(c ^ 2 * d)) * t ^ 2 = z2 at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hz9 : -1 + c * t = z9 at *
  generalize hz10 : 1 + c * t = z10 at *
  generalize hz11 : -d = z11 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4 hz9 hz10 hz11
  grind

theorem rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real : rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi07_02_04Rule006XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real RootDefinedPowerLaws.real
    RootOfProductLaws.real StrictOrderLaws.real

/-- 7.2.4 #19: splitting into two integrals. -/
theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (rp : RootDefinedPowerLaws I P) (rm : RootOfProductLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.conditions
      rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.body rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.result
      rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected, rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrectedTemplate,
    rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "d2" = d2, env "e1" = e1,
    env "e2" = e2, env "f" = f, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, he2, ho1, hi1, hl1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  subst he1
  subst he2
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbdn := chc.eventually_sqrt_factors_defined_ne_zero ic hbd
  have hbdr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbdn.1.mono fun _ h => h.1
  have hbds5 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbdn.2.mono fun _ h => Or.inl h.1
  have hbdr7 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbdn.1.mono fun _ h => h.2
  have hbds7 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbdn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdr52 := ic.root_sq _ hbdr5.self_of_nhds
  have hbds5u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds)
  have hbds50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds
  have hbdr72 := ic.root_sq _ hbdr7.self_of_nhds
  have hbds7u0 := ic.radicand_ne_zero_of_root_ne_zero hbdr7.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds)
  have hbds70 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds
  have hbw9 : ∀ᶠ x in 𝓝 t, P.powDefined (1 + c * x) p :=
    (hbdr7.and hbds7).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw90 := K.ne_zero _ _ hbw9.self_of_nhds
  have hbw10 : ∀ᶠ x in 𝓝 t, P.powDefined (-1 + c * x) p :=
    (hbdr5.and hbds5).mono fun x ⟨h1, h2⟩ => rp.defined _ _ h1
      (ic.radicand_ne_zero_of_root_ne_zero h1 (K.ne_zero_of_ne_zero_or_powDefined_neg_one h2))
  have hbw100 := K.ne_zero _ _ hbw10.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (d1 + c * d1 * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd5 : ∀ᶠ x in 𝓝 t, P.powDefined (d2 + (-(c * d2)) * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hrm1 : P.powDefined d1 p ∧
      P.pow (d1 + c * d1 * t) p =
        P.pow d1 p * P.pow (1 + c * t) p := by
    have h := hbb.self_of_nhds
    rw [show d1 + c * d1 * t = d1 * (1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbdr7.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbdr7.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds7.self_of_nhds)) h
  have hme1 := hrm1.1
  have hrm2 : P.powDefined (-d2) p ∧
      P.pow (d2 + (-(c * d2)) * t) p =
        P.pow (-d2) p * P.pow (-1 + c * t) p := by
    have h := hbc.self_of_nhds
    rw [show d2 + (-(c * d2)) * t = -d2 * (-1 + c * t) by ring] at h ⊢
    exact rm.mul _ _ _ hbdr5.self_of_nhds
      (ic.radicand_ne_zero_of_root_ne_zero hbdr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbds5.self_of_nhds)) h
  have hme2 := hrm2.1
  have hg1 : ¬f ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => d1 + c * d1 * v)
    hd4.self_of_nhds (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d2 + (-(c * d2)) * v) hd5.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbe.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbd.self_of_nhds hbds5u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
  have hp2 : P.pow (d2 + (-(c * d2)) * t) (p + 1) = P.pow (d2 + (-(c * d2)) * t) p *
    (d2 + (-(c * d2)) * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d1 + c * d1 * t) (p + 1) = P.pow (d1 + c * d1 * t) p * (d1 + c * d1 * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp5 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4, hp5]
  simp only [hrm1.2]
  simp only [hrm2.2]
  clear hba hbb hbc hbd hbe hbdr5 hbds5 hbdr7 hbds7 hbw9 hbw10 hd1 hd2 hd3 hd4 hd5 h1 h2 hp1 hp2
    hp3 hp4 hp5
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize P.pow (d2 + (-(c * d2)) * t) (p + 1) = W3 at *
  generalize P.pow (d1 + c * d1 * t) (p + 1) = W4 at *
  generalize P.pow (d2 + (-(c * d2)) * t) p = W5 at *
  generalize P.pow (d1 + c * d1 * t) p = W6 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W7 at *
  generalize P.pow (f * t) (m + 2) = W8 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize P.pow (-1 + c * t) p = W9 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow (1 + c * t) p = W10 at *
  generalize P.pow (f * t) m = W11 at *
  generalize P.pow (-d2) p = W12 at *
  generalize P.pow d1 p = W13 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d1 + c * d1 * t = z2 at *
  generalize hz3 : d2 + (-(c * d2)) * t = z3 at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hz10 : 1 + c * t = z10 at *
  generalize hz11 : -1 + c * t = z11 at *
  generalize hz13 : -d2 = z13 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz3 hz5 hz10 hz11 hz13
  grind

theorem rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_real : rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected.HoldsForAllExponents .real :=
  rubi07_02_04Rule024XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshReductionNondegenerateCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real RootDefinedPowerLaws.real
    RootOfProductLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 7.2.4 #13: splitting into two integrals. -/
theorem rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.conditions
      rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.body rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.result
      rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, ho1, hl1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbcn := chc.eventually_sqrt_factors_defined_ne_zero ic hbc
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbcn.1.mono fun _ h => h.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbcn.2.mono fun _ h => Or.inl h.1
  have hbcr6 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbcn.1.mono fun _ h => h.2
  have hbcs6 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hbcr62 := ic.root_sq _ hbcr6.self_of_nhds
  have hbcs6u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr6.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds)
  have hbcs60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4, hbcr6, hbcs6] with x hba hbb hbc hbd hbcr4
      hbcs4 hbcr6 hbcs6
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4
    have hbcs60 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs6
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v))
    hbd.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbc.self_of_nhds hbcs4u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbb.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => 1 + c * v) (ic.root _ hbcr6.self_of_nhds hbcs6u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => -1 + c * v) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_inv (by grind))).const_mul _).fun_mul
    h1).fun_neg)).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => 1 + c * v) (ic.root _ hbcr6.self_of_nhds hbcs6u0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (hasDerivAt_fun_comp (f := fun v => -1 + c * v) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_inv (by grind))).const_mul _).fun_mul
    h2).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hbcr6 hbcs6 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z2 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize I.root (-1 + c * t) 2 = z3 at *
  generalize I.root (1 + c * t) 2 = z4 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * (z3 * z4) := ⟨z1 * (z3 * z4)⁻¹, by field_simp⟩
  obtain rfl : d = -kk ^ 2 :=
    mul_right_cancel₀ (mul_ne_zero hbcs4u0 hbcs6u0)
      (by linear_combination hbb2 - kk ^ 2 * (hbcr42 * z4 ^ 2 + (-1 + c * t) * hbcr62))
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbcr42, hbcr62]
  field_simp
  grind

theorem rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real :=
  rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex :=
  rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `√(1 + c x) √(-1 + c x)` has derivative `c² x / (√(1 + c x) √(-1 + c x))` where `1 < c x`. -/
theorem Section07_02_04.hasDerivAt_product_of_conjugate_sqrts {c t : ℝ} (h : 1 < c * t) :
    HasDerivAt (fun w => Real.sqrt (1 + c * w) * Real.sqrt (-1 + c * w))
      (c ^ 2 * t * (Real.sqrt (1 + c * t) * Real.sqrt (-1 + c * t))⁻¹) t := by
  have l1 : HasDerivAt (fun w => 1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add 1
  have l2 : HasDerivAt (fun w => -1 + c * w) c t := by
    simpa using ((hasDerivAt_id t).const_mul c).const_add (-1)
  have u0 : Real.sqrt (1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  have w0 : Real.sqrt (-1 + c * t) ≠ 0 := Real.sqrt_ne_zero'.2 (by linarith)
  refine ((l1.sqrt (by linarith)).mul (l2.sqrt (by linarith))).congr_deriv ?_
  have hu := Real.sq_sqrt (show (0 : ℝ) ≤ 1 + c * t by linarith)
  have hw := Real.sq_sqrt (show (0 : ℝ) ≤ -1 + c * t by linarith)
  field_simp
  linear_combination c * hu + c * hw

/-- `d + e x²` with `e = -c² d` splits as `(-d) (1 + c x) (-1 + c x)` under a power. -/
theorem Section07_02_04.quadratic_rpow_eq_product_of_linear_rpows {d c p x : ℝ} (hx : 1 < c * x) (h : d < 0 ∨ ∃ k : ℤ, p = k) :
    (d + -(c ^ 2 * d) * x ^ 2) ^ p = (-d) ^ p * ((1 + c * x) ^ p * (-1 + c * x) ^ p) := by
  rw [show d + -(c ^ 2 * d) * x ^ 2 = -d * ((1 + c * x) * (-1 + c * x)) by ring]
  rcases h with h | ⟨k, rfl⟩
  · rw [Real.mul_rpow (by linarith) (mul_nonneg (by linarith) (by linarith)),
      Real.mul_rpow (by linarith) (by linarith)]
  · simp only [Real.rpow_intCast, mul_zpow]

theorem Section07_02_04.rpow_sub_half_eq_mul_inv_sqrt {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

/-- A base raised to `3/2` (not an integer) is defined only when it is positive. -/
theorem Section07_02_04.pos_of_rpow_three_halves_defined {u : ℝ}
    (h : (∃ n, FieldInterpretation.real.toInt? (3 * 2⁻¹) = some n ∧ (n < 0 → ¬u = 0)) ∨
      0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = ↑k) : 0 < u := by
  rcases h with ⟨m, hm, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).1 hm) (Toolkit.three_halves_ne_intCast m)
  · exact h
  · exact absurd hk (Toolkit.three_halves_ne_intCast k)

end

end OSR.Rubi

namespace OSR.Rubi
section
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc : ArccoshDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.conditions rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.body rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.result rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(c ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hn1 : c * x - 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x + 1)) * h)
  have hn2 : c * x + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H5) (by linear_combination -(d * (c * x - 1)) * h)
  have hp1 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1 * (c * x - 1) ^ k1 * (c * x + 1) ^ k1) k1 (L.pow.ne_zero _ _ H5)
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow])
  have hp2 := L.pow_eq_of_zpow_eq (v := -1 * d) (e := (k1 : 𝕜)) (r := (-1 : 𝕜) ^ k1 * d ^ k1) k1 (mul_ne_zero (by norm_num) (H1))
      (by push_cast; ring) (by
      rw [show -1 * d = (-1 : 𝕜) * d by ring, mul_zpow])
  have hz1 : (-1 : 𝕜) ^ (k1 - 1) = (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : d ^ (k1 - 1) = d ^ k1 * d⁻¹ := zpow_eq_of_exponent_shift (n := k1) H1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : (c * x - 1) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c * x - 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz4 : (c * x + 1) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c * x + 1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn2 1 (-1) (by ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  have hn3 : 1 + c * x ≠ 0 := fun h => hn2 (by linear_combination h)
  have hb1 : (1 + c * x) ^ (k1 - 1) = (c * x + 1) ^ k1 * (c * x + 1)⁻¹ := by
    rw [show 1 + c * x = (c * x + 1) by ring, hz4]
  have hp4 := L.pow_eq_of_half_integer_exponent (v := 1 + c * x) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (1 + c * x) 2 * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1)) hn3)
      (by push_cast; ring) (by rw [hb1] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hn4 : -1 + c * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hb2 : (-1 + c * x) ^ (k1 - 1) = (c * x - 1) ^ k1 * (c * x - 1)⁻¹ := by
    rw [show -1 + c * x = (c * x - 1) by ring, hz3]
  have hp5 := L.pow_eq_of_half_integer_exponent (v := -1 + c * x) (e := (k1 : 𝕜) + -1 * 1 * 2⁻¹) (r := I.root (-1 + c * x) 2 * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹)) (k1 - 1) (L.root_pow _ _ ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1)) hn4)
      (by push_cast; ring) (by rw [hb2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  have hp6 := L.pow_eq_of_zpow_eq (v := d + (-(c ^ 2 * d)) * x ^ 2) (e := (k1 : 𝕜) + -1 * 1) (r := (-1 : 𝕜) ^ k1 * (-1 : 𝕜)⁻¹ * (d ^ k1 * d⁻¹) * ((c * x - 1) ^ k1 * (c * x - 1)⁻¹) * ((c * x + 1) ^ k1 * (c * x + 1)⁻¹)) (k1 - 1) ((L.pow.ne_zero _ _ H5))
      (by push_cast; ring) (by
      rw [show d + (-(c ^ 2 * d)) * x ^ 2 = (-1 : 𝕜) * d * (c * x - 1) * (c * x + 1) by ring, mul_zpow, mul_zpow, mul_zpow, hz1, hz2, hz3, hz4])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, and_true]
  have hn5 : -1 + c * x ≠ 0 := neg_one_add_ne_zero_of_arccosh_linear hc (a := 0) (b := c) (x := x)
      (hN.mono fun v hv => Eq.mp (congrArg (I.fnDefined .arccosh) (by ring)) hv.1.2) H4 (by ring)
  refine ⟨⟨⟨hp4.1, hp5.1⟩, ⟨hp6.1, H6⟩, H7⟩, ⟨⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, hp2.1, mul_ne_zero (by norm_num) ((L.root_of_pos _ Hg1).2)⟩, fun _ => FunctionHasDerivativeAt.arccosh hc H6 hn5 rfl⟩, ?_⟩
  have hs1 := L.root_sq (1 + c * x) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k1 * (c * x + 1) ^ k1 * (c * x - 1) ^ k1 * d ^ k1 * b * c * I.root (-1 + c * x) 2)) / (2 * (k1 : 𝕜) * I.root (1 + c * x) 2 * (c * x - 1) * (c * x + 1))) hs1 ?_
  have hs2 := L.root_sq (-1 + c * x) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1))
  refine eq_of_eq_add_mul_sub ((-((-1 : 𝕜) ^ k1 * (c * x + 1) ^ k1 * (c * x - 1) ^ k1 * d ^ k1 * b * c)) / (2 * (k1 : 𝕜) * I.root (1 + c * x) 2 * I.root (-1 + c * x) 2 * (c * x - 1))) hs2 ?_
  have hx1 : (k1 : 𝕜) ≠ 0 := (L.root_of_pos _ Hg1).2
  have hx2 : I.root (1 + c * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).2.1) ((hc.root _ H6).2.2))
  have hx3 : I.root (-1 + c * x) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (hc.root _ H6).1) hn5)
  have hn6 : c * x - 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : c * x + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize (-1 : 𝕜) ^ k1 = X1 at *
  generalize d ^ k1 = X2 at *
  generalize (c * x - 1) ^ k1 = X3 at *
  generalize (c * x + 1) ^ k1 = X4 at *
  generalize I.root (1 + c * x) 2 = X5 at *
  generalize I.root (-1 + c * x) 2 = X6 at *
  generalize I.fn .arccosh (c * x) = X7 at *
  generalize eD1 : c * x - 1 = D1 at *
  generalize eD2 : c * x + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_real : rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.HoldsForAllExponents .real := rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_complex : rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction.HoldsForAllExponents .complex := rubi07_02_04Rule008QuadraticBinomialPowerTimesLinearInArccoshOverXReduction_holds_of_laws InterpretationLaws.complex .complex

end

end
end OSR.Rubi
