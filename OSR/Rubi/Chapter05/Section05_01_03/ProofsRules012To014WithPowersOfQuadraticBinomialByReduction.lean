module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_03.StatedRules003To034
public import OSR.Toolkit.SampleValues
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section05_01_03.false_of_arccos_lower_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals[1]!.2) : False := by
  norm_num [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inr hb)

theorem Section05_01_03.arccos_power_lowering_reduction_applies_at_zero :
    (∀ g∈rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" u) rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) "x" 0) rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary];positivity

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction_not_holds_real_integer_exponents : ¬ rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.conditions rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.body rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.result rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary false false) 0 Section05_01_03.arccos_power_lowering_reduction_applies_at_zero.1 Section05_01_03.arccos_power_lowering_reduction_applies_at_zero.2.1
  exact ⟨rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction.integrals[1]!, by simp [rubi05_01_03Rule012QuadraticBinomialPowerTimesPowerOfLinearInArccosReduction],Section05_01_03.false_of_arccos_lower_power_residual_defined _ 0 0 Section05_01_03.arccos_power_lowering_reduction_applies_at_zero.2.1.self_of_nhds⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.1.3 #9: lowering `n` by 1. -/
theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.conditions
      rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.body rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.result
      rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hba (fun x => by ring)
  have hbar5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne_zero_of_root_ne_zero hbar5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add (((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real :=
  rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule013PowerOfLinearInArcsinOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

/-- 5.1.3 #10: lowering `n` by 1. -/
theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.conditions
      rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.body rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.result
      rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbar52 := ic.root_sq _ hbar5.self_of_nhds
  have hbas5u0 := ic.radicand_ne_zero_of_root_ne_zero hbar5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds)
  have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * x ^ 2) = 0 ∨ P.powDefined (1 + (-(c ^ 2 * x ^ 2))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  have hdi3 : ∀ᶠ x in 𝓝 t, ¬I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbar5, hbas5] with x hba hbb hbc hbd hbe hbar5 hbas5
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbe1 : I.root (d + (-(c ^ 2 * d)) * x ^ 2) 2 ≠ 0 := fun h => hbe0 (by rw [h]; simp)
    have hbas50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas50 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) (ic.root _ hbc.self_of_nhds hbd0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_add ((((hasDerivAt_fun_comp (f := fun v => 1 + (-(c ^ 2 * v ^ 2)))
    (ic.root _ hbar5.self_of_nhds hbas5u0) (((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).fun_neg).const_add _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    (ic.root _ hbc.self_of_nhds hbd0) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_inv (by grind))).const_mul _).fun_mul h1)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbar5 hbas5 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (d + (-(c ^ 2 * d)) * t ^ 2) 2 = z1 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z2 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z3 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z3 = z2 at *
  have hbe_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbe0
  field_simp
  subst hz2
  grind

theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real :=
  rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_03Rule014PowerOfLinearInArccosOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi
