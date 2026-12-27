module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules003To079AndUnreleasedRules076To079
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRule075
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Rubi section 5.3.7: the arctangent as two logarithms, over ℂ

`arctan w = (i/2) ln (1 - i w) - (i/2) ln (1 + i w)`, for `w = a + b x^n`, `a + b f^(c + d x)`, their inverses, and linear `w`.  Only
the half of the cut of the arctangent where `1 - i w` is a negative real number is left out.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The derivatives of `1 - i w` and `1 - i/w`. -/
theorem Section05_03_07.hasDerivAt_one_sub_I_mul_and_I_mul_inv {w : ℂ → ℂ} {w' t : ℂ} (hw : HasDerivAt w w' t) (h : w' ≠ 0) :
    (HasDerivAt (fun v => 1 + -1 * Complex.I * w v) (-1 * Complex.I * w') t ∧ -1 * Complex.I * w' ≠ 0) ∧
      (w t ≠ 0 → HasDerivAt (fun v => 1 + -1 * Complex.I * (w v)⁻¹) (-1 * Complex.I * (-w' / w t ^ 2)) t ∧
        -1 * Complex.I * (-w' / w t ^ 2) ≠ 0) :=
  ⟨⟨(hw.const_mul _).const_add _, by simp [h]⟩, fun h0 => ⟨((hw.fun_inv h0).const_mul _).const_add _, by simp [h, h0]⟩⟩

/-- `b f^(c + d x)` varies for `f ≠ 1`. -/
theorem Section05_03_07.hasDerivAt_exponential_linear_ne_zero (E : HeadInterpretation ℂ) {a b c d f t : ℂ} (h : (PowerExtension.complexWithHeads E).powDefined f (c + d * t)) (hb : b ≠ 0)
    (hd : d ≠ 0) (hf : f ≠ 1) :
    HasDerivAt (fun v => a + b * (PowerExtension.complexWithHeads E).pow f (c + d * v))
        (b * ((PowerExtension.complexWithHeads E).pow f (c + d * t) * Complex.log f * d)) t ∧
      b * ((PowerExtension.complexWithHeads E).pow f (c + d * t) * Complex.log f * d) ≠ 0 := by
  have L := InterpretationLaws.complexWithHeads E
  have f0 : f ≠ 0 := L.pow.ne_zero _ _ h
  refine ⟨((hasDerivAt_fun_comp (f := fun v => c + d * v) (L.alg.const_base f _ f0) (hasStrictDerivAt_affine c d t).hasDerivAt).const_mul
    b).const_add a, mul_ne_zero hb (mul_ne_zero (mul_ne_zero (L.alg.ne_zero _ _ h) fun h0 => hf ?_) hd)⟩
  rw [← Complex.exp_log f0, h0, Complex.exp_zero]

/-- `b x^n` varies for `n ≠ 0`. -/
theorem Section05_03_07.exists_hasDerivAt_binomial_ne_zero (E : HeadInterpretation ℂ) {a b n t : ℂ} (h : (PowerExtension.complexWithHeads E).powDefined t n) (hb : b ≠ 0) (hn : n ≠ 0) :
    ∃ w' : ℂ, HasDerivAt (fun v => a + b * (PowerExtension.complexWithHeads E).pow v n) w' t ∧ w' ≠ 0 := by
  have L := InterpretationLaws.complexWithHeads E
  have t0 : t ≠ 0 := L.pow.ne_zero _ _ h
  have h1 := L.hasDerivAt_pow_comp (p := n) (hasDerivAt_id' t) (.inr h)
  have h2 : (PowerExtension.complexWithHeads E).powDefined t (n + -1) := by simpa using L.pow.shift_defined _ _ (-1) h
  exact ⟨_, (h1.const_mul b).const_add a, by simp [hb, hn, L.alg.ne_zero _ _ h2]⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_07Rule003ArctanOfBinomialOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule003ArctanOfBinomialOverXExpansion.heads rubi05_03_07Rule003ArctanOfBinomialOverXExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule003ArctanOfBinomialOverXExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_07Rule003ArctanOfBinomialOverXExpansion.heads]) (fun E hE => branchCutsAreThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule003ArctanOfBinomialOverXExpansion.heads) (by simp [rubi05_03_07Rule003ArctanOfBinomialOverXExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule003ArctanOfBinomialOverXExpansion] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hx, hA⟩, x0⟩ := hv
    obtain ⟨w', h1, h2⟩ := Section05_03_07.exists_hasDerivAt_binomial_ne_zero E (a := env "a") (t := v) hx hc.1 hc.2
    have h3 := (Section05_03_07.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).1
    exact ⟨_, by simp [hi', hx], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_07Rule003ArctanOfBinomialOverXExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hx, hA⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have a1 : 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n") = 1 + -1 * Complex.I * (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n")) := by ring
    have a2 : 1 + Complex.I * env "a" + Complex.I * env "b" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n") = 1 + Complex.I * (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow (env "x") (env "n")) := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', hx, x0] using g1, by simpa [hi', hx, x0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_07Rule004ArccotOfBinomialOverXExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule004ArccotOfBinomialOverXExpansion.heads rubi05_03_07Rule004ArccotOfBinomialOverXExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule004ArccotOfBinomialOverXExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_07Rule004ArccotOfBinomialOverXExpansion.heads]) (fun E hE => branchCutsAreThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule004ArccotOfBinomialOverXExpansion.heads) (by simp [rubi05_03_07Rule004ArccotOfBinomialOverXExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule004ArccotOfBinomialOverXExpansion] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨⟨hx, w0⟩, hA⟩, x0⟩ := hv
    obtain ⟨w', h1, h2⟩ := Section05_03_07.exists_hasDerivAt_binomial_ne_zero E (a := env "a") (t := v) hx hc.1 hc.2
    have h3 := (Section05_03_07.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).2 w0
    exact ⟨_, by simp [hi', hx, w0], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_07Rule004ArccotOfBinomialOverXExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨⟨hx, w0⟩, hA⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    exact ⟨by simpa [hi', hx, x0, w0] using g1, by simpa [hi', hx, x0, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_07Rule007ArctanOfLinearInExpExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule007ArctanOfLinearInExpExpansion.heads rubi05_03_07Rule007ArctanOfLinearInExpExpansion .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c", "d"] (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule007ArctanOfLinearInExpExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_07Rule007ArctanOfLinearInExpExpansion.heads]) (fun E hE => branchCutsAreThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule007ArctanOfLinearInExpExpansion.heads) (by simp [rubi05_03_07Rule007ArctanOfLinearInExpExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule007ArctanOfLinearInExpExpansion] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hx, hA⟩ := hv
    replace hx := hx.resolve_left (by simp)
    obtain ⟨h1, h2⟩ := Section05_03_07.hasDerivAt_exponential_linear_ne_zero E (a := env "a") (t := v) hx hc.1 hc.2.1 hc.2.2
    have h3 := (Section05_03_07.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).1
    exact ⟨_, by simp [hi', hx], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_07Rule007ArctanOfLinearInExpExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hx, hA⟩ := hd
    replace hx := hx.resolve_left (by simp)
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have a1 : 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * (PowerExtension.complexWithHeads E).pow (env "f") (env "c" + env "d" * env "x") = 1 + -1 * Complex.I * (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow (env "f") (env "c" + env "d" * env "x")) := by ring
    have a2 : 1 + Complex.I * env "a" + Complex.I * env "b" * (PowerExtension.complexWithHeads E).pow (env "f") (env "c" + env "d" * env "x") = 1 + Complex.I * (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow (env "f") (env "c" + env "d" * env "x")) := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', hx] using g1, by simpa [hi', hx] using g2, by rw [e]⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_07Rule008ArccotOfLinearInExpExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule008ArccotOfLinearInExpExpansion.heads rubi05_03_07Rule008ArccotOfLinearInExpExpansion .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c", "d"] (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule008ArccotOfLinearInExpExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_07Rule008ArccotOfLinearInExpExpansion.heads]) (fun E hE => branchCutsAreThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule008ArccotOfLinearInExpExpansion.heads) (by simp [rubi05_03_07Rule008ArccotOfLinearInExpExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule008ArccotOfLinearInExpExpansion] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hx, w0⟩, hA⟩ := hv
    replace hx := hx.resolve_left (by simp)
    obtain ⟨h1, h2⟩ := Section05_03_07.hasDerivAt_exponential_linear_ne_zero E (a := env "a") (t := v) hx hc.1 hc.2.1 hc.2.2
    have h3 := (Section05_03_07.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).2 w0
    exact ⟨_, by simp [hi', hx, w0], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_07Rule008ArccotOfLinearInExpExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hx, w0⟩, hA⟩ := hd
    replace hx := hx.resolve_left (by simp)
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    exact ⟨by simpa [hi', hx, w0] using g1, by simpa [hi', hx, w0] using g2, by rw [e]⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion.heads rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c", "d"] (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion.heads]) (fun E hE => branchCutsAreThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion.heads) (by simp [rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hm, hx, hA⟩ := hv
    replace hx := hx.resolve_left (by simp)
    obtain ⟨h1, h2⟩ := Section05_03_07.hasDerivAt_exponential_linear_ne_zero E (a := env "a") (t := v) hx hc.1 hc.2.1 hc.2.2
    have h3 := (Section05_03_07.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).1
    exact ⟨_, by simp [hi', hx], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_07Rule009XPowerTimesArctanOfLinearInExpExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hm, hx, hA⟩ := hd
    replace hx := hx.resolve_left (by simp)
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    have a1 : 1 + -1 * Complex.I * env "a" + -1 * Complex.I * env "b" * (PowerExtension.complexWithHeads E).pow (env "f") (env "c" + env "d" * env "x") = 1 + -1 * Complex.I * (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow (env "f") (env "c" + env "d" * env "x")) := by ring
    have a2 : 1 + Complex.I * env "a" + Complex.I * env "b" * (PowerExtension.complexWithHeads E).pow (env "f") (env "c" + env "d" * env "x") = 1 + Complex.I * (env "a" + env "b" * (PowerExtension.complexWithHeads E).pow (env "f") (env "c" + env "d" * env "x")) := by ring
    simp only [a1, a2]
    exact ⟨by simpa [hi', hx, hm] using g1, by simpa [hi', hx, hm] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion.heads rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["f"] ["c", "d"] (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion.heads]) (fun E hE => branchCutsAreThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion.heads) (by simp [rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨hm, ⟨hx, w0⟩, hA⟩ := hv
    replace hx := hx.resolve_left (by simp)
    obtain ⟨h1, h2⟩ := Section05_03_07.hasDerivAt_exponential_linear_ne_zero E (a := env "a") (t := v) hx hc.1 hc.2.1 hc.2.2
    have h3 := (Section05_03_07.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).2 w0
    exact ⟨_, by simp [hi', hx, w0], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_07Rule010XPowerTimesArccotOfLinearInExpExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hm, ⟨hx, w0⟩, hA⟩ := hd
    replace hx := hx.resolve_left (by simp)
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    exact ⟨by simpa [hi', hx, hm, w0] using g1, by simpa [hi', hx, hm, w0] using g2, by rw [e]; ring⟩

/-- Off the half of the branch cut of the arctangent where the two logarithms give the other value, over ℂ. -/
theorem rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion.heads rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_halfImaginaryUnitTimesDifference (by decide) (by decide) rfl rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion.heads, Heads.imaginaryUnit])
    (by simp [rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion.heads]) (fun E hE => branchCutsAreThin_of_deriv fun env hc v hv => ?_) fun E hi hi' env hd hcut => ?_
  · obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion.heads) (by simp [rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion] at hc hv ⊢
    read_rule at hc hv ⊢
    simp only [hi]
    obtain ⟨⟨hA, hl⟩, x0⟩ := hv
    obtain ⟨h1, h2⟩ : HasDerivAt (fun v => env "v0" + env "v1" * v) (env "v1") v ∧ env "v1" ≠ 0 :=
      ⟨(hasStrictDerivAt_affine (env "v0") (env "v1") v).hasDerivAt, hc⟩
    have h3 := (Section05_03_07.hasDerivAt_one_sub_I_mul_and_I_mul_inv h1 h2).1
    exact ⟨_, by simp [hi'], h3.1, h3.2⟩
  · replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have hcut := hcut _ (List.mem_singleton_self _)
    simp only [rubi05_03_07Rule075ArctanOfLinearTimesLogOfLinearOverLinearExpansion] at hd hcut ⊢
    read_rule at hd hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hA, hl⟩, x0⟩ := hd
    obtain ⟨g1, g2, e⟩ := arctan_eq_half_I_ln_sub_ln_of_defined hA hcut
    exact ⟨by simpa [hi', hl, x0] using g1, by simpa [hi', hl, x0] using g2, by rw [e]; ring⟩

end OSR.Rubi
