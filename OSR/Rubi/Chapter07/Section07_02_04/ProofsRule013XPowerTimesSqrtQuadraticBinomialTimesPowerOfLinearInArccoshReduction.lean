module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.RootsOfQuadratics

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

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

theorem rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_04Rule013XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccoshReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
