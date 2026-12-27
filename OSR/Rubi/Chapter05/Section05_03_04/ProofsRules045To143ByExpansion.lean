module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules007To163AndUnreleasedRules148To161
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 5.3.4: the arctangent as two logarithms, over ℂ

`arctan w = (i/2) ln (1 - i w) - (i/2) ln (1 + i w)`, for `w = c x^n` or `w = 1/(c x^n)`.  Only the half of the cut of the arctangent
where `1 - i w` is a negative real number is left out.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivatives of `1 - i w` and `1 - i/w`. -/
theorem Section05_03_04.hasDerivAt_one_sub_I_mul_and_I_mul_inv {w : ℂ → ℂ} {w' t : ℂ} (hw : HasDerivAt w w' t) (h : w' ≠ 0) :
    (HasDerivAt (fun v => 1 + -1 * Complex.I * w v) (-1 * Complex.I * w') t ∧ -1 * Complex.I * w' ≠ 0) ∧
      (w t ≠ 0 → HasDerivAt (fun v => 1 + -1 * Complex.I * (w v)⁻¹) (-1 * Complex.I * (-w' / w t ^ 2)) t ∧
        -1 * Complex.I * (-w' / w t ^ 2) ≠ 0) :=
  ⟨⟨(hw.const_mul _).const_add _, by simp [h]⟩, fun h0 => ⟨((hw.fun_inv h0).const_mul _).const_add _, by simp [h, h0]⟩⟩

/-- `c x^n` varies for `c ≠ 0` and `n ≠ 0`. -/
theorem Section05_03_04.exists_hasDerivAt_monomial_ne_zero (E : HeadInterpretation ℂ) {c n t : ℂ} (h : (PowerExtension.complexWithHeads E).powDefined t n) (hc : c ≠ 0) (hn : n ≠ 0) :
    ∃ w' : ℂ, HasDerivAt (fun v => c * (PowerExtension.complexWithHeads E).pow v n) w' t ∧ w' ≠ 0 := by
  have L := InterpretationLaws.complexWithHeads E
  have h1 := L.hasDerivAt_pow_comp (p := n) (hasDerivAt_id' t) (.inr h)
  have h2 : (PowerExtension.complexWithHeads E).powDefined t (n + -1) := by simpa using L.pow.shift_defined _ _ (-1) h
  exact ⟨_, h1.const_mul c, by simp [hc, hn, L.alg.ne_zero _ _ h2]⟩

/-- `1 - i c` is off the cut if `c²` is a real number greater than `-1`. -/
theorem Section05_03_04.one_sub_I_mul_mem_slitPlane {E : HeadInterpretation ℂ} {c : ℂ} (h : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (1 + c ^ 2)) :
    1 + -1 * Complex.I * c ∈ Complex.slitPlane := by
  have h1 : (1 + c ^ 2).im = 0 := by simpa using h.2.1
  have h2 : 0 < (1 + c ^ 2).re := by simpa using h.2.2
  simp only [Complex.add_im, Complex.add_re, Complex.one_im, Complex.one_re, sq, Complex.mul_im, Complex.mul_re] at h1 h2
  by_cases h3 : c.re = 0
  · refine .inl ?_
    have h4 : (1 + -1 * Complex.I * c).re = 1 + c.im := by simp
    rw [h4]
    rw [h3] at h2
    nlinarith
  · refine .inr ?_
    have h4 : (1 + -1 * Complex.I * c).im = -c.re := by simp
    rw [h4]
    exact neg_ne_zero.2 h3

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion.heads rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion.heads]) (fun E hE => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion.heads) (by simp [rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "c" = 0
    · refine .inr fun v hv => ?_
      simp only [rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨hA, x0⟩ := hv
      simp [hi, hi', c0]
    refine .inl ⟨[.ne (.var "c") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, c0],
      branchCutsAreThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hA, x0⟩ := hv
    have c0 := hc
    obtain ⟨w', h1, h2⟩ : ∃ w', HasDerivAt (fun v => env "c" * v) w' v ∧ w' ≠ 0 := ⟨_, by simpa using (hasDerivAt_id' v).const_mul (env "c"), c0⟩
    have h3 := (Section05_03_04.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).1
    exact ⟨_, by simp [hi'], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_04Rule045ArctanOverQuadraticBinomialExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have a1 : 1 + -1 * Complex.I * env "c" * env "x" = 1 + -1 * Complex.I * (env "c" * env "x") := by ring
    have a2 : 1 + Complex.I * env "c" * env "x" = 1 + Complex.I * (env "c" * env "x") := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', x0] using g1, by simpa [hi', x0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion.heads rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion.heads]) (fun E hE => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion.heads) (by simp [rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "c" = 0
    · refine .inr fun v hv => ?_
      simp only [rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨⟨w0, hA⟩, x0⟩ := hv
      exact absurd (by rw [c0, zero_mul]) w0
    refine .inl ⟨[.ne (.var "c") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, c0],
      branchCutsAreThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨w0, hA⟩, x0⟩ := hv
    have c0 := hc
    obtain ⟨w', h1, h2⟩ : ∃ w', HasDerivAt (fun v => env "c" * v) w' v ∧ w' ≠ 0 := ⟨_, by simpa using (hasDerivAt_id' v).const_mul (env "c"), c0⟩
    have h3 := (Section05_03_04.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).2 w0
    exact ⟨_, by simp [hi', w0], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_04Rule046ArccotOverQuadraticBinomialExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    exact ⟨by simpa [hi', x0, w0] using g1, by simpa [hi', x0, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_04Rule140ArctanOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule140ArctanOverBinomialExpansion.heads rubi05_03_04Rule140ArctanOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule140ArctanOverBinomialExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_04Rule140ArctanOverBinomialExpansion.heads]) (fun E hE => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule140ArctanOverBinomialExpansion.heads) (by simp [rubi05_03_04Rule140ArctanOverBinomialExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "a" = 0
    · refine .inr fun v hv => ?_
      simp only [rubi05_03_04Rule140ArctanOverBinomialExpansion] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨hA, x0⟩ := hv
      simp [hi, hi', c0]
    refine .inl ⟨[.ne (.var "a") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, c0],
      branchCutsAreThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rubi05_03_04Rule140ArctanOverBinomialExpansion] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hA, x0⟩ := hv
    have c0 := hc
    obtain ⟨w', h1, h2⟩ : ∃ w', HasDerivAt (fun v => env "a" * v) w' v ∧ w' ≠ 0 := ⟨_, by simpa using (hasDerivAt_id' v).const_mul (env "a"), c0⟩
    have h3 := (Section05_03_04.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).1
    exact ⟨_, by simp [hi'], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_04Rule140ArctanOverBinomialExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have a1 : 1 + -1 * Complex.I * env "a" * env "x" = 1 + -1 * Complex.I * (env "a" * env "x") := by ring
    have a2 : 1 + Complex.I * env "a" * env "x" = 1 + Complex.I * (env "a" * env "x") := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', x0] using g1, by simpa [hi', x0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_04Rule141ArccotOverBinomialExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule141ArccotOverBinomialExpansion.heads rubi05_03_04Rule141ArccotOverBinomialExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule141ArccotOverBinomialExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_04Rule141ArccotOverBinomialExpansion.heads]) (fun E hE => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule141ArccotOverBinomialExpansion.heads) (by simp [rubi05_03_04Rule141ArccotOverBinomialExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "a" = 0
    · refine .inr fun v hv => ?_
      simp only [rubi05_03_04Rule141ArccotOverBinomialExpansion] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨⟨w0, hA⟩, x0⟩ := hv
      exact absurd (by rw [c0, zero_mul]) w0
    refine .inl ⟨[.ne (.var "a") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, c0],
      branchCutsAreThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rubi05_03_04Rule141ArccotOverBinomialExpansion] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨w0, hA⟩, x0⟩ := hv
    have c0 := hc
    obtain ⟨w', h1, h2⟩ : ∃ w', HasDerivAt (fun v => env "a" * v) w' v ∧ w' ≠ 0 := ⟨_, by simpa using (hasDerivAt_id' v).const_mul (env "a"), c0⟩
    have h3 := (Section05_03_04.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).2 w0
    exact ⟨_, by simp [hi', w0], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_04Rule141ArccotOverBinomialExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    exact ⟨by simpa [hi', x0, w0] using g1, by simpa [hi', x0, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion.heads rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion.heads]) (fun E hE => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion.heads) (by simp [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "c" = 0
    · refine .inr fun v hv => ?_
      simp only [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨⟨hl, ⟨hx, hA⟩⟩, x0⟩ := hv
      simp [hi, hi', c0, hx]
    by_cases n0 : env "n" = 0
    · refine .inr fun v hv => ?_
      have L := InterpretationLaws.complexWithHeads E
      simp only [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion] at hc hv ⊢
      read_rule at hc hv ⊢
      obtain ⟨⟨hl, ⟨hx, hA⟩⟩, x0⟩ := hv
      have h1 : (PowerExtension.complexWithHeads E).pow v (env "n") = 1 := by
        have := L.pow.pow_int v 0
        simpa [n0] using this
      have h2 := Section05_03_04.one_sub_I_mul_mem_slitPlane (E := E) (c := env "c") (by simpa using (hc.resolve_left (not_not.2 n0)))
      refine ⟨by simp [hi', hx], ?_⟩
      simp only [hi, h1]
      simpa using h2
    refine .inl ⟨[.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, c0, n0],
      branchCutsAreThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hl, ⟨hx, hA⟩⟩, x0⟩ := hv
    obtain ⟨c0, n0⟩ := hc
    obtain ⟨w', h1, h2⟩ := Section05_03_04.exists_hasDerivAt_monomial_ne_zero E (t := v) hx c0 n0
    have h3 := (Section05_03_04.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).1
    exact ⟨_, by simp [hi', hx], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_04Rule142LogOfXPowerTimesArctanOfXPowerOverXExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hl, ⟨hx, hA⟩⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have a1 : 1 + -1 * Complex.I * env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n") = 1 + -1 * Complex.I * (env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n")) := by ring
    have a2 : 1 + Complex.I * env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n") = 1 + Complex.I * (env "c" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n")) := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', x0, hx, hl] using g1, by simpa [hi', x0, hx, hl] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion.heads rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion.heads]) (fun E hE => branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion.heads) (by simp [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    by_cases c0 : env "c" = 0
    · refine .inr fun v hv => ?_
      simp only [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion] at hv ⊢
      read_rule at hv ⊢
      obtain ⟨⟨hl, ⟨⟨hx, w0⟩, hA⟩⟩, x0⟩ := hv
      exact absurd (by rw [c0, zero_mul]) w0
    by_cases n0 : env "n" = 0
    · refine .inr fun v hv => ?_
      have L := InterpretationLaws.complexWithHeads E
      simp only [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion] at hc hv ⊢
      read_rule at hc hv ⊢
      obtain ⟨⟨hl, ⟨⟨hx, w0⟩, hA⟩⟩, x0⟩ := hv
      have h1 : (PowerExtension.complexWithHeads E).pow v (env "n") = 1 := by
        have := L.pow.pow_int v 0
        simpa [n0] using this
      have h2 := Section05_03_04.one_sub_I_mul_mem_slitPlane (E := E) (c := (env "c")⁻¹) (by simpa using (hc.resolve_left (not_not.2 n0)).2)
      refine ⟨by simp [hi', hx, c0, L.alg.ne_zero _ _ hx], ?_⟩
      simp only [hi, h1]
      simpa using h2
    refine .inl ⟨[.ne (.var "c") (.int 0), .ne (.var "n") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, c0, n0],
      branchCutsAreThin_of_deriv fun env hc v hv => ?_⟩
    simp only [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion] at hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hl, ⟨⟨hx, w0⟩, hA⟩⟩, x0⟩ := hv
    obtain ⟨c0, n0⟩ := hc
    obtain ⟨w', h1, h2⟩ := Section05_03_04.exists_hasDerivAt_monomial_ne_zero E (t := v) hx c0 n0
    have h3 := (Section05_03_04.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).2 w0
    exact ⟨_, by simp [hi', w0, hx], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_04Rule143LogOfXPowerTimesArccotOfXPowerOverXExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hl, ⟨⟨hx, w0⟩, hA⟩⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    exact ⟨by simpa [hi', x0, hx, hl, w0] using g1, by simpa [hi', x0, hx, hl, w0] using g2, by rw [e]; ring⟩

end OSR.Rubi
