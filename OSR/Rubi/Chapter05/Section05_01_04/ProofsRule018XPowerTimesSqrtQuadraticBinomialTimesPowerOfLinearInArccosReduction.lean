module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules001To023WithPowersOfLinearInArccosOrArcsin
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.RootsOfQuadratics

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real_integer_exponents : rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[0]! ∈ rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  have g1:=gs _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[1]! ∈ rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  have g2:=gs _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[2]! ∈ rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1 g2
  rcases hm:intValue? (env "m") with _ | m
  · have hs:=source.self_of_nhds
    simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm] at hs
  have em:env "m"=(m:ℝ) := (intValue?_eq_some_iff _ _).1 hm
  have mm:m<0 := by exact_mod_cast (show (m:ℝ)<0 by linarith)
  have hcM:env "m"+1≠0 := by linarith
  have hm1:intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have hm2:intValue? (env "m"+2)=some (m+2) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := Section05_01.strict_bounds_of_eventually_bounds (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn] at hs
  have ft:env "f"*t≠0 := by intro bad;rw [mul_eq_zero] at bad;grind
  have hf:env "f"≠0 := left_ne_zero_of_mul ft
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt 1 (env "d") (env "d") (-(env "c")^2) (env "e") hd (by ring) E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arccos (env "c"*z))^j
  let M1 : ℝ→ℝ := fun z=>(env "f"*z)^(m+1)
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+(-(env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+(-(env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arccos (env "c"*y)) ((-(env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arccos bounds.1.ne' bounds.2.ne).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P ((-(env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arccos (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  have wD:HasDerivAt M1 ((env "m"+1)*(env "f"*t)^m*env "f") t := by
    apply ((hasDerivAt_zpow (m+1) (env "f"*t) (Or.inl ft)).comp t ((hasDerivAt_id' t).const_mul (env "f"))).congr_deriv
    simp only [add_sub_cancel_right]
    push_cast
    rw [em]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,jn,j1,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne',hm1,hm2,hcM,hf] at hz ⊢ ; grind
  · have sr:=slopes _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals[0]!∈rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
    have ss:=slopes _ (show rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals[1]!∈rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals by simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
    norm_num [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hm,mm,hn,hj,hm1,hm2,assignmentWithIntegralValues] at sr ss ⊢
    have S1:HasDerivAt (Φ "I1") (M1 t*(env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) t := by simpa only [M1,sub_eq_add_neg] using sr
    have S2:HasDerivAt (Φ "I2") ((M1 t*(env "f"*t))*P t/R t) t := by
      convert ss using 1
      dsimp [M1,P,R]
      rw [show m+2=m+1+1 by ring,zpow_add_one₀ ft (m+1)]
      simp only [neg_mul,div_eq_mul_inv]
    have result := Toolkit.hasDerivAt_monomial_mul_sqrt_mul_power_recurrence R P M1 (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) (-(env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) (env "f") (env "m") ((env "f"*t)^m) t rt hf hcM (Toolkit.hasDerivAt_sqrt_const_add_mul_sq _ _ t pos) pD wD S1 S2
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [M1,P,R]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz,hf,hcM]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.4 #18: splitting into two integrals. -/
theorem rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions
      rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result
      rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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
  have hbcn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbc.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬f ^ 2 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbcr4, hbcs4] with x hba hbb hbc hbd hbcr4 hbcs4
    have hba0 := K.ne_zero _ _ hba
    have hbd0 := K.ne_zero _ _ hbd
    have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hbb2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v))
    hbd.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbc.self_of_nhds hbcs40 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbb.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbcr4.self_of_nhds hbcs4u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbcs40)).const_mul _).fun_mul h1)).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbb.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbcr4.self_of_nhds hbcs4u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbcs40)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbcr4 hbcs4 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  generalize P.pow (f * t) (m + 1) = W3 at *
  generalize P.pow (f * t) (m + 2) = W4 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * z3 = z4 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbcs4u0 (by linear_combination -hbb2 + kk ^ 2 * hbcr42)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real :=
  rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_04Rule018XPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi
