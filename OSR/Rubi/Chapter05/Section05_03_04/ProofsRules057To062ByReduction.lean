module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules003To010AndUnreleasedRules150To151OfXPowerAndLinearPowerByParts
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: rules whose result contains the imaginary unit, over ℂ off the branch cuts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The derivative of `(a + b arctan w)^(p + 1)`. -/
theorem Section05_03_04.hasDerivAt_add_mul_arctan_pow_add_one (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) {w : 𝕜 → 𝕜} {w' a b p t : 𝕜} (hw : HasDerivAt w w' t)
    (hA : I.arctanDefined (w t)) (hP : P.powDefined (a + b * I.arctan (w t)) p) :
    P.powDefined (a + b * I.arctan (w t)) (p + 1) ∧ 1 + w t ^ 2 ≠ 0 ∧
      HasDerivAt (fun v => P.pow (a + b * I.arctan (w v)) (p + 1))
        ((p + 1) * P.pow (a + b * I.arctan (w t)) p * (b * ((1 + w t ^ 2)⁻¹ * w'))) t := by
  have h := (L.powDefined_add_one_iff (u := a + b * I.arctan (w t)) (p := p)).2 hP
  obtain ⟨-, h2, h3⟩ := hasDerivAt_add_mul_arctan_pow L A hw hA h
  exact ⟨h, h2, by rwa [show p + 1 + -1 = p by ring] at h3⟩

/-- `1 + u² = (i + u) (-i + u) = (i - u) (-i - u)`. -/
theorem Section05_03_04.I_add_ne_zero_and_I_sub_ne_zero {u : ℂ} (h : 1 + u ^ 2 ≠ 0) : Complex.I + u ≠ 0 ∧ Complex.I - u ≠ 0 :=
  ⟨fun h0 => h (by linear_combination (u - Complex.I) * h0 + Complex.I_sq),
    fun h0 => h (by linear_combination -(u + Complex.I) * h0 + Complex.I_sq)⟩

theorem Section05_03_04.inv_I_add_and_inv_I_sub {u : ℂ} (h : 1 + u ^ 2 ≠ 0) : (Complex.I + u)⁻¹ = (-Complex.I + u) * (1 + u ^ 2)⁻¹ ∧
    (Complex.I - u)⁻¹ = (-Complex.I - u) * (1 + u ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := I_add_ne_zero_and_I_sub_ne_zero h
  constructor <;> rw [eq_mul_inv_iff_mul_eq₀ h]
  · rw [inv_mul_eq_iff_eq_mul₀ h1]
    linear_combination Complex.I_sq
  · rw [inv_mul_eq_iff_eq_mul₀ h2]
    linear_combination Complex.I_sq

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit])
    (fun E _ env _ => Section05_03_04.branchCutsAreThin_arctan _ env (by simp)) fun E hE env hc t hF => ?_
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads) (by simp [rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule057XTimesPowerOfLinearInArctanOverQuadraticBinomialReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨e0, p1, b0, c0⟩ := hc
  obtain ⟨⟨⟨hA, hP⟩, h1⟩, -⟩ := ht
  have hw := Section05_03_04.hasDerivAt_const_mul_id (env "c") t
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by rw [e0]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  have g4 : 1 + (env "c" * t) ^ 2 ≠ 0 := right_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, g2, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow_add_one L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨n1, n2⟩ := Section05_03_04.I_add_ne_zero_and_I_sub_ne_zero g4
  have n3 : Complex.I + -1 * env "c" * t ≠ 0 := by
    rw [show Complex.I + -1 * env "c" * t = Complex.I - env "c" * t by ring]
    exact n2
  have e2 : (Complex.I + -1 * env "c" * t)⁻¹ = (-Complex.I - env "c" * t) * (1 + (env "c" * t) ^ 2)⁻¹ := by
    rw [show Complex.I + -1 * env "c" * t = Complex.I - env "c" * t by ring]
    exact (Section05_03_04.inv_I_add_and_inv_I_sub g4).2
  have q1 : env "e" ≠ 0 := e0 ▸ mul_ne_zero (pow_ne_zero 2 c0) d0
  have q2 : env "c" * env "d" ≠ 0 := mul_ne_zero c0 d0
  have q4 : env "b" * env "e" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero b0 q1) p1
  refine ⟨_, fun _ => -1 * 1 * (env "c" * env "d")⁻¹, _, fun v z => rfl, (g3.const_mul (-1 * Complex.I)).mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (powerAwayFromLogCut E).pow (env "a" + env "b" * (complexAwayFromLogCut E).arctan (env "c" * t)) (env "p") = V
  rw [e2, eU, e0]
  field_simp
  ring

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads, Heads.imaginaryUnit])
    (fun E _ env _ => Section05_03_04.branchCutsAreThin_arccot (by decide) env (by simp)) fun E hE env hc t hF => ?_
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads) (by simp [rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule058XTimesPowerOfLinearInArccotOverQuadraticBinomialReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨e0, p1, b0⟩ := hc
  obtain ⟨⟨⟨⟨q0, hA⟩, hP⟩, h1⟩, -⟩ := ht
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have t0 : t ≠ 0 := right_ne_zero_of_mul q0
  have hw := (Section05_03_04.hasDerivAt_const_mul_id (env "c") t).fun_inv q0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by rw [e0]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  have g4 : 1 + (env "c" * t) ^ 2 ≠ 0 := right_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, g2, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow_add_one L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨n1, n2⟩ := Section05_03_04.I_add_ne_zero_and_I_sub_ne_zero g4
  have e1 : 1 + (env "c" * t)⁻¹ ^ 2 = (1 + (env "c" * t) ^ 2) * ((env "c" * t) ^ 2)⁻¹ := by
    field_simp
    ring
  have n3 : Complex.I + -1 * env "c" * t ≠ 0 := by
    rw [show Complex.I + -1 * env "c" * t = Complex.I - env "c" * t by ring]
    exact n2
  have e2 : (Complex.I + -1 * env "c" * t)⁻¹ = (-Complex.I - env "c" * t) * (1 + (env "c" * t) ^ 2)⁻¹ := by
    rw [show Complex.I + -1 * env "c" * t = Complex.I - env "c" * t by ring]
    exact (Section05_03_04.inv_I_add_and_inv_I_sub g4).2
  have q1 : env "e" ≠ 0 := e0 ▸ mul_ne_zero (pow_ne_zero 2 c0) d0
  have q2 : env "c" * env "d" ≠ 0 := mul_ne_zero c0 d0
  have q4 : env "b" * env "e" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero b0 q1) p1
  refine ⟨_, fun _ => -1 * 1 * (env "c" * env "d")⁻¹, _, fun v z => rfl, (g3.const_mul (Complex.I)).mul_const (env "b" * env "e" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (powerAwayFromLogCut E).pow (env "a" + env "b" * (complexAwayFromLogCut E).arctan ((env "c" * t)⁻¹)) (env "p") = V
  rw [e1, e2, eU, e0]
  field_simp
  ring

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction.heads rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction.heads, Heads.imaginaryUnit])
    (fun E _ env _ => Section05_03_04.branchCutsAreThin_arctan _ env (by simp)) fun E hE env hc t hF => ?_
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction.heads) (by simp [rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule061PowerOfLinearInArctanOverProductOfXAndQuadraticBinomialReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨e0, p1, b0⟩ := hc
  obtain ⟨⟨⟨hA, hP⟩, h0⟩, -⟩ := ht
  have h1 := right_ne_zero_of_mul h0
  have t0 := left_ne_zero_of_mul h0
  have hw := Section05_03_04.hasDerivAt_const_mul_id (env "c") t
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by rw [e0]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  have g4 : 1 + (env "c" * t) ^ 2 ≠ 0 := right_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, g2, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow_add_one L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨n1, n2⟩ := Section05_03_04.I_add_ne_zero_and_I_sub_ne_zero g4
  have e2 : (Complex.I + env "c" * t)⁻¹ = (-Complex.I + env "c" * t) * (1 + (env "c" * t) ^ 2)⁻¹ :=
    (Section05_03_04.inv_I_add_and_inv_I_sub g4).1
  have q3 : t * (Complex.I + env "c" * t) ≠ 0 := mul_ne_zero t0 n1
  have q4 : env "b" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero b0 d0) p1
  refine ⟨_, fun _ => Complex.I * (env "d")⁻¹, _, fun v z => rfl, (g3.const_mul (-1 * Complex.I)).mul_const (env "b" * env "d" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (powerAwayFromLogCut E).pow (env "a" + env "b" * (complexAwayFromLogCut E).arctan (env "c" * t)) (env "p") = V
  rw [mul_inv t, e2, eU]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Off the branch cut of the arctangent. -/
theorem rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction.heads rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction.heads, Heads.imaginaryUnit])
    (fun E _ env _ => Section05_03_04.branchCutsAreThin_arccot (by decide) env (by simp)) fun E hE env hc t hF => ?_
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction.heads) (by simp [rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have ht := hF.self_of_nhds
  simp only [rubi05_03_04Rule062PowerOfLinearInArccotOverProductOfXAndQuadraticBinomialReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi]
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨e0, p1, b0⟩ := hc
  obtain ⟨⟨⟨⟨q0, hA⟩, hP⟩, h0⟩, -⟩ := ht
  have h1 := right_ne_zero_of_mul h0
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul q0
  have t0 : t ≠ 0 := right_ne_zero_of_mul q0
  have hw := (Section05_03_04.hasDerivAt_const_mul_id (env "c") t).fun_inv q0
  have eU : env "d" + env "e" * t ^ 2 = env "d" * (1 + (env "c" * t) ^ 2) := by rw [e0]; ring
  have d0 : env "d" ≠ 0 := left_ne_zero_of_mul (eU ▸ h1)
  have g4 : 1 + (env "c" * t) ^ 2 ≠ 0 := right_ne_zero_of_mul (eU ▸ h1)
  obtain ⟨g1, g2, g3⟩ := Section05_03_04.hasDerivAt_add_mul_arctan_pow_add_one L A hw hA (a := env "a") (b := env "b") (p := env "p") hP
  obtain ⟨n1, n2⟩ := Section05_03_04.I_add_ne_zero_and_I_sub_ne_zero g4
  have e1 : 1 + (env "c" * t)⁻¹ ^ 2 = (1 + (env "c" * t) ^ 2) * ((env "c" * t) ^ 2)⁻¹ := by
    field_simp
    ring
  have e2 : (Complex.I + env "c" * t)⁻¹ = (-Complex.I + env "c" * t) * (1 + (env "c" * t) ^ 2)⁻¹ :=
    (Section05_03_04.inv_I_add_and_inv_I_sub g4).1
  have q3 : t * (Complex.I + env "c" * t) ≠ 0 := mul_ne_zero t0 n1
  have q4 : env "b" * env "d" * (env "p" + 1) ≠ 0 := mul_ne_zero (mul_ne_zero b0 d0) p1
  refine ⟨_, fun _ => Complex.I * (env "d")⁻¹, _, fun v z => rfl, (g3.const_mul (Complex.I)).mul_const (env "b" * env "d" * (env "p" + 1))⁻¹,
    hasDerivAt_const _ _, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (powerAwayFromLogCut E).pow (env "a" + env "b" * (complexAwayFromLogCut E).arctan ((env "c" * t)⁻¹)) (env "p") = V
  rw [e1, mul_inv t, e2, eU]
  field_simp
  ring_nf
  simp only [Complex.I_sq]
  ring

end OSR.Rubi
