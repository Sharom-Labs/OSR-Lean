module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.SampleValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_01.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.RootsOfQuadratics

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem Section05_01_03.arcsin_sqrt_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" u) rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" 0) rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule009SqrtQuadraticBinomialTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

theorem Section05_01_03.arccos_sqrt_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" u) rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" 0) rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary];positivity

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section05_01_03.false_of_arcsin_lower_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals[1]!.2) : False := by
  norm_num [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inr hb)

theorem Section05_01_03.arcsin_power_lowering_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" u) rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" 0) rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction_not_holds_real_integer_exponents : ¬ rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.conditions rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.body rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.result rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) 0 Section05_01_03.arcsin_power_lowering_reduction_applies_at_zero.1 Section05_01_03.arcsin_power_lowering_reduction_applies_at_zero.2.1
  exact ⟨rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction.integrals[1]!, by simp [rubi05_01_03Rule011QuadraticBinomialPowerTimesPowerOfLinearInArcsinReduction],Section05_01_03.false_of_arcsin_lower_power_residual_defined _ 0 0 Section05_01_03.arcsin_power_lowering_reduction_applies_at_zero.2.1.self_of_nhds⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real_integer_exponents : rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[0]! ∈ rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  have g1:=gs _ (show rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions[1]! ∈ rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions by simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
  norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*(-(env "c")^2) := by linarith
  have bounds := Section05_01.strict_bounds_of_eventually_bounds (env "c") t (by
    filter_upwards [source] with z hz
    norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn] at hz
    tauto)
  have pos : 0<1+(-(env "c")^2)*t^2 := by nlinarith [mul_pos (by linarith[bounds.1]:0<1+env "c"*t) (by linarith[bounds.2]:0<1-env "c"*t)]
  have hs:=source.self_of_nhds
  norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+(-(env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt_one_add _ _ _ hd E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+(-(env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arccos (env "c"*z))^j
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
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega
    simp only [neg_mul] at good rpos
    rcases hl with rfl | rfl <;> norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn,hj,jn,j1,good.le,good.ne',rpos.ne'] at hz ⊢ <;> grind
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    simp only [neg_mul] at good rpos
    norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne'] at hz ⊢ ; grind
  · have sr:=slopes _ (show rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals[0]!∈rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals by simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
    have ss:=slopes _ (show rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals[1]!∈rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals by simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction])
    norm_num [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,hn,hj,assignmentWithIntegralValues] at sr ss ⊢
    have result := Toolkit.hasDerivAt_sqrt_mul_power_by_parts R P (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) (-(env "c")^2) (-(env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arccos (env "c"*t))^(j-1)) t rt (Real.sq_sqrt pos.le) (Toolkit.hasDerivAt_sqrt_one_add_mul_sq _ t pos) pD
      (by simpa only [sub_eq_add_neg] using sr)
      (by simpa only [P,R,neg_mul,div_eq_mul_inv] using ss)
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [R,P]
    rw [rq z]
    simp only [neg_mul,sub_eq_add_neg] at hz nz ⊢
    generalize Real.sqrt (1 + -((env "c")^2*z^2))=S at nz ⊢
    field_simp [nz]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.3 #10: splitting into two integrals. -/
theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.conditions
      rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.result
      rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hbb.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2)))
    hbb.self_of_nhds hbbs30 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbbr3.self_of_nhds hbbs3u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_inv hbbs30)).const_mul _).fun_mul h1)).fun_add
    ((((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hba.self_of_nhds (by grind))
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2))) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_neg).const_add _)).fun_inv
    hbbs30)).const_mul _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_real : rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .real :=
  rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_complex : rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule010SqrtQuadraticBinomialTimesPowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

end OSR.Rubi
