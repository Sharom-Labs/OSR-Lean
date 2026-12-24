module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.ImaginaryLogarithmFactor
public import OSR.Rubi.C4.S4_7_7.StatedExponentialFactors
public import OSR.Toolkit.AddedTerm
public import OSR.Toolkit.BranchCutPoints
public import OSR.Toolkit.BranchCutShapes
public import OSR.Toolkit.EllipticPiFactor
public import OSR.Toolkit.ImaginaryVariable
public import OSR.Toolkit.LawsWithHeads
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Statements

@[expose] public section

/-! # Rubi section 4.7.7: a locally constant factor made of exponentials -/

namespace OSR.Rubi.S4_7_7

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

theorem rule9_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule9_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule9_offCut.conditions rule9_offCut.body rule9_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rule9_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd]
  · have h := varies_of_hasDerivAt (t := t) (fun v => (((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul (Complex.I)).const_mul 2).cexp.const_mul (1)).const_add (-1)))
      (.of_forall fun v => mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (by simp [hcs])))
    refine h.congr_near (.of_forall fun v => ?_)
    simp only [evalF, evalArgsF, hι, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
    simp only [show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl]
    push_cast
    ring_nf

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule9_offCut_v2fractional_complex : CRule.HoldsFX rule9_offCut.heads rule9_offCut .complex := by
  refine ⟨by simp [Supported, rule9_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule9_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule9_offCut.conditions (cutAway rule9_offCut.body rule9_offCut.offCutComplex)
    rule9_offCut.result rule9_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule9_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "n" = p at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  simp only [show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl, show ∀ u, (Interp.complex.withExt E).sin u = Complex.sin u from fun _ => rfl, show ∀ u, (Interp.complex.withExt E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hw := hC
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn := hwp.mono fun v h => A.ne_zero _ _ h
  have hwt := hwp.self_of_nhds
  have hw0 := hwn.self_of_nhds
  obtain ⟨hF1, hF2⟩ := hF
  have hS := hF2.self_of_nhds
  have hSe : ∀ᶠ v in 𝓝 t, Complex.sin (d + e * v) = -Complex.I / 2 * (-1 + Complex.exp (2 * Complex.I * (d + e * v))) * Complex.exp (-(Complex.I * (d + e * v))) := .of_forall fun v => by
    have h0 := Complex.exp_ne_zero (Complex.I * (d + e * v))
    have e1 : Complex.exp (-(d + e * v) * Complex.I) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have e2 : Complex.exp ((d + e * v) * Complex.I) = Complex.exp (Complex.I * (d + e * v)) := by ring_nf
    have e3 : Complex.exp (2 * Complex.I * (d + e * v)) = Complex.exp (Complex.I * (d + e * v)) * Complex.exp (Complex.I * (d + e * v)) := by
      rw [← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-(Complex.I * (d + e * v))) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [Complex.exp_neg]
    skip
    rw [Complex.sin, e1, e2, e3, e4]
    generalize Complex.exp (Complex.I * (d + e * v)) = q at *
    field_simp
    ring
  have hwd : HasDerivAt (fun v => -1 + Complex.exp (2 * Complex.I * (d + e * v))) _ t := (show DifferentiableAt ℂ (fun v => -1 + Complex.exp (2 * Complex.I * (d + e * v))) t by fun_prop).hasDerivAt
  have hgd : HasDerivAt (fun v => Complex.I * (d + e * v)) _ t := (show DifferentiableAt ℂ (fun v => Complex.I * (d + e * v)) t by fun_prop).hasDerivAt
  have key := hasDerivAt_exponential_quotient E (p := p) hwd hgd hSe hS hwt
  have he : ∀ᶠ x in 𝓝 t, ¬Complex.exp (Complex.I * p * (d + e * x)) = 0 ∨ (PowerExt.complexWith E).powDefined (Complex.exp (Complex.I * p * (d + e * x))) (-1) :=
    .of_forall fun v => .inl (Complex.exp_ne_zero _)
  have hwn' := hwn.mono fun v h => (.inl h : _ ∨ (PowerExt.complexWith E).powDefined ((PowerExt.complexWith E).pow (-1 + Complex.exp (2 * Complex.I * (d + e * v))) p) (-1))
  have hw1 : (-1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p ≠ 0 := hw0
  have he0 := Complex.exp_ne_zero (Complex.I * p * (d + e * t))
  refine ⟨⟨⟨hF1, hwp⟩, he⟩, fun Φ hΦ => ⟨⟨hF2, hwp, hwn'⟩, ?_⟩⟩
  refine ((key.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show p * (Complex.I * (d + e * t)) = Complex.I * p * (d + e * t) by ring]
    generalize Complex.exp (Complex.I * p * (d + e * t)) = z at *
    generalize (-1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p = w at *
    field_simp
    ring
  · beta_reduce
    rw [show p * (Complex.I * (d + e * v)) = Complex.I * p * (d + e * v) by ring]
    ring

theorem rule10_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule10_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule10_offCut.conditions rule10_offCut.body rule10_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rule10_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd]
  · have h := varies_of_hasDerivAt (t := t) (fun v => (((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul (Complex.I)).const_mul 2).cexp.const_mul (1)).const_add (1)))
      (.of_forall fun v => mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (by simp [hcs])))
    refine h.congr_near (.of_forall fun v => ?_)
    simp only [evalF, evalArgsF, hι, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
    simp only [show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl]
    push_cast
    ring_nf

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule10_offCut_v2fractional_complex : CRule.HoldsFX rule10_offCut.heads rule10_offCut .complex := by
  refine ⟨by simp [Supported, rule10_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule10_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule10_offCut.conditions (cutAway rule10_offCut.body rule10_offCut.offCutComplex)
    rule10_offCut.result rule10_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule10_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "n" = p at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  simp only [show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl, show ∀ u, (Interp.complex.withExt E).sin u = Complex.sin u from fun _ => rfl, show ∀ u, (Interp.complex.withExt E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hw := hC
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn := hwp.mono fun v h => A.ne_zero _ _ h
  have hwt := hwp.self_of_nhds
  have hw0 := hwn.self_of_nhds
  obtain ⟨hF1, hF2⟩ := hF
  have hS := hF2.self_of_nhds
  have hSe : ∀ᶠ v in 𝓝 t, Complex.cos (d + e * v) = 1 / 2 * (1 + Complex.exp (2 * Complex.I * (d + e * v))) * Complex.exp (-(Complex.I * (d + e * v))) := .of_forall fun v => by
    have h0 := Complex.exp_ne_zero (Complex.I * (d + e * v))
    have e1 : Complex.exp (-(d + e * v) * Complex.I) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have e2 : Complex.exp ((d + e * v) * Complex.I) = Complex.exp (Complex.I * (d + e * v)) := by ring_nf
    have e3 : Complex.exp (2 * Complex.I * (d + e * v)) = Complex.exp (Complex.I * (d + e * v)) * Complex.exp (Complex.I * (d + e * v)) := by
      rw [← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-(Complex.I * (d + e * v))) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [Complex.exp_neg]
    skip
    rw [Complex.cos, e1, e2, e3, e4]
    generalize Complex.exp (Complex.I * (d + e * v)) = q at *
    field_simp
    ring
  have hwd : HasDerivAt (fun v => 1 + Complex.exp (2 * Complex.I * (d + e * v))) _ t := (show DifferentiableAt ℂ (fun v => 1 + Complex.exp (2 * Complex.I * (d + e * v))) t by fun_prop).hasDerivAt
  have hgd : HasDerivAt (fun v => Complex.I * (d + e * v)) _ t := (show DifferentiableAt ℂ (fun v => Complex.I * (d + e * v)) t by fun_prop).hasDerivAt
  have key := hasDerivAt_exponential_quotient E (p := p) hwd hgd hSe hS hwt
  have he : ∀ᶠ x in 𝓝 t, ¬Complex.exp (Complex.I * p * (d + e * x)) = 0 ∨ (PowerExt.complexWith E).powDefined (Complex.exp (Complex.I * p * (d + e * x))) (-1) :=
    .of_forall fun v => .inl (Complex.exp_ne_zero _)
  have hwn' := hwn.mono fun v h => (.inl h : _ ∨ (PowerExt.complexWith E).powDefined ((PowerExt.complexWith E).pow (1 + Complex.exp (2 * Complex.I * (d + e * v))) p) (-1))
  have hw1 : (1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p ≠ 0 := hw0
  have he0 := Complex.exp_ne_zero (Complex.I * p * (d + e * t))
  refine ⟨⟨⟨hF1, hwp⟩, he⟩, fun Φ hΦ => ⟨⟨hF2, hwp, hwn'⟩, ?_⟩⟩
  refine ((key.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show p * (Complex.I * (d + e * t)) = Complex.I * p * (d + e * t) by ring]
    generalize Complex.exp (Complex.I * p * (d + e * t)) = z at *
    generalize (1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p = w at *
    field_simp
    ring
  · beta_reduce
    rw [show p * (Complex.I * (d + e * v)) = Complex.I * p * (d + e * v) by ring]
    ring

theorem rule25_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule25_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule25_offCut.conditions rule25_offCut.body rule25_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rule25_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd]
  · have h := varies_of_hasDerivAt (t := t) (fun v => (((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul (Complex.I)).const_mul 2).cexp.const_mul (1)).const_add (1)))
      (.of_forall fun v => mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (by simp [hcs])))
    refine h.congr_near (.of_forall fun v => ?_)
    simp only [evalF, evalArgsF, hι, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
    simp only [show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl]
    push_cast
    ring_nf

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule25_offCut_v2fractional_complex : CRule.HoldsFX rule25_offCut.heads rule25_offCut .complex := by
  refine ⟨by simp [Supported, rule25_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule25_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule25_offCut.conditions (cutAway rule25_offCut.body rule25_offCut.offCutComplex)
    rule25_offCut.result rule25_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule25_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "n" = p at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  simp only [show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl, show ∀ u, (Interp.complex.withExt E).sin u = Complex.sin u from fun _ => rfl, show ∀ u, (Interp.complex.withExt E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hw := hC
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn := hwp.mono fun v h => A.ne_zero _ _ h
  have hwt := hwp.self_of_nhds
  have hw0 := hwn.self_of_nhds
  obtain ⟨hF1, hFf, hF2⟩ := hF
  have hS := hF2.self_of_nhds
  have hSe : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).fn .sec (d + e * v) = (1 / 2 * (1 + Complex.exp (2 * Complex.I * (d + e * v))) * Complex.exp (-(Complex.I * (d + e * v))))⁻¹ := .of_forall fun v => by
    have h0 := Complex.exp_ne_zero (Complex.I * (d + e * v))
    have e1 : Complex.exp (-(d + e * v) * Complex.I) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have e2 : Complex.exp ((d + e * v) * Complex.I) = Complex.exp (Complex.I * (d + e * v)) := by ring_nf
    have e3 : Complex.exp (2 * Complex.I * (d + e * v)) = Complex.exp (Complex.I * (d + e * v)) * Complex.exp (Complex.I * (d + e * v)) := by
      rw [← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-(Complex.I * (d + e * v))) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [Complex.exp_neg]
    rw [fc.sec_eq]
    congr 1
    change Complex.cos _ = _
    rw [Complex.cos, e1, e2, e3, e4]
    generalize Complex.exp (Complex.I * (d + e * v)) = q at *
    field_simp
    ring
  have hwd : HasDerivAt (fun v => 1 + Complex.exp (2 * Complex.I * (d + e * v))) _ t := (show DifferentiableAt ℂ (fun v => 1 + Complex.exp (2 * Complex.I * (d + e * v))) t by fun_prop).hasDerivAt
  have hgd : HasDerivAt (fun v => Complex.I * (d + e * v)) _ t := (show DifferentiableAt ℂ (fun v => Complex.I * (d + e * v)) t by fun_prop).hasDerivAt
  have key := hasDerivAt_exponential_quotient_inv E (p := p) hwd hgd hSe hS hwt
  have he : ∀ᶠ x in 𝓝 t, ¬Complex.exp (Complex.I * p * (d + e * x)) = 0 ∨ (PowerExt.complexWith E).powDefined (Complex.exp (Complex.I * p * (d + e * x))) (-1) :=
    .of_forall fun v => .inl (Complex.exp_ne_zero _)
  have hwn' := hwn.mono fun v h => (.inl h : _ ∨ (PowerExt.complexWith E).powDefined ((PowerExt.complexWith E).pow (1 + Complex.exp (2 * Complex.I * (d + e * v))) p) (-1))
  have hw1 : (1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p ≠ 0 := hw0
  have he0 := Complex.exp_ne_zero (Complex.I * p * (d + e * t))
  refine ⟨⟨hF1, hwp, hwn'⟩, fun Φ hΦ => ⟨⟨⟨hwp, hFf, hF2⟩, he⟩, ?_⟩⟩
  refine ((key.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show p * (Complex.I * (d + e * t)) = Complex.I * p * (d + e * t) by ring]
    generalize Complex.exp (Complex.I * p * (d + e * t)) = z at *
    generalize (1 + Complex.exp (2 * Complex.I * (d + e * t))) ^ p = w at *
    field_simp
    ring
  · beta_reduce
    rw [show p * (Complex.I * (d + e * v)) = Complex.I * p * (d + e * v) by ring]
    ring

theorem rule26_offCut_cut (E : Ext ℂ) (hE : E.Admits HeadSem.complex rule26_offCut.heads) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      rule26_offCut.conditions rule26_offCut.body rule26_offCut.offCutComplex := by
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  refine cutThin_of_varies fun env hcs t hF e he => ?_
  obtain rfl := List.mem_singleton.1 he
  simp [rule26_offCut, CondF, DefinedF, evalF] at hcs
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp [DefinedF, evalF, evalArgsF, DefinedArgsF, hι, hιd]
  · have h := varies_of_hasDerivAt (t := t) (fun v => (((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d")).const_mul (-Complex.I)).const_mul 2).cexp.const_mul (-1)).const_add (1)))
      (.of_forall fun v => mul_ne_zero (by norm_num) (mul_ne_zero (Complex.exp_ne_zero _) (by simp [hcs])))
    refine h.congr_near (.of_forall fun v => ?_)
    simp only [evalF, evalArgsF, hι, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
    simp only [show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl]
    push_cast
    ring_nf

/-- Off the branch cut of the new base, over ℂ. -/
theorem rule26_offCut_v2fractional_complex : CRule.HoldsFX rule26_offCut.heads rule26_offCut .complex := by
  refine ⟨by simp [Supported, rule26_offCut.heads, Heads.imaginaryUnit], fun E hE => ⟨rule26_offCut_cut E hE, ?_⟩⟩
  have hι : (Interp.complex.withExt E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).1
  have hιd : (Interp.complex.withExt E).ext.headDefined ⟨"nums1", "i"⟩ [] := (imaginaryUnit_complex (List.mem_singleton.2 rfl) hE).2
  change AntiderivRecHoldsF _ _ "x" rule26_offCut.conditions (cutAway rule26_offCut.body rule26_offCut.offCutComplex)
    rule26_offCut.result rule26_offCut.integrals
  intro env hcs t hF'
  have fc := FunCalc.complexWith E
  have K := PowerCalc.complexWith E
  have A := PowerAlg.complexWith E
  have hF := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).1
  have hC := hF'.mono fun v h => ((definedF_cutAway_complex _ _).1 h).2
  rw [evalF_cutAway]
  clear hF' hcs
  simp [rule26_offCut, DefinedF, evalF, evalArgsF, DefinedArgsF, recEnv, hι, hιd, K.pow_neg_one] at hF hC ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "F" = F, env "n" = p at *
  simp only [show ∀ u q, (PowerExt.complexWith E).pow u q = u ^ q from fun _ _ => rfl] at hC ⊢
  simp only [show ∀ u, (Interp.complex.withExt E).exp u = Complex.exp u from fun _ => rfl, show ∀ u, (Interp.complex.withExt E).sin u = Complex.sin u from fun _ => rfl, show ∀ u, (Interp.complex.withExt E).cos u = Complex.cos u from fun _ => rfl] at hF hC ⊢
  have hw := hC
  have hwp := hw.mono fun v h => (show (PowerExt.complexWith E).powDefined _ p from .inl h)
  have hwn := hwp.mono fun v h => A.ne_zero _ _ h
  have hwt := hwp.self_of_nhds
  have hw0 := hwn.self_of_nhds
  obtain ⟨hF1, hFf, hF2⟩ := hF
  have hS := hF2.self_of_nhds
  have hSe : ∀ᶠ v in 𝓝 t, (Interp.complex.withExt E).fn .csc (d + e * v) = (-Complex.I / 2 * (1 + -Complex.exp (-(2 * Complex.I * (d + e * v)))) * Complex.exp (-(-(Complex.I * (d + e * v)))))⁻¹ := .of_forall fun v => by
    have h0 := Complex.exp_ne_zero (Complex.I * (d + e * v))
    have e1 : Complex.exp (-(d + e * v) * Complex.I) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg]; ring_nf
    have e2 : Complex.exp ((d + e * v) * Complex.I) = Complex.exp (Complex.I * (d + e * v)) := by ring_nf
    have e3 : Complex.exp (-(2 * Complex.I * (d + e * v))) = (Complex.exp (Complex.I * (d + e * v)))⁻¹ * (Complex.exp (Complex.I * (d + e * v)))⁻¹ := by
      rw [← Complex.exp_neg, ← Complex.exp_add]; ring_nf
    have e4 : Complex.exp (-(-(Complex.I * (d + e * v)))) = Complex.exp (Complex.I * (d + e * v)) := by
      rw [neg_neg]
    rw [fc.csc_eq]
    congr 1
    change Complex.sin _ = _
    rw [Complex.sin, e1, e2, e3, e4]
    generalize Complex.exp (Complex.I * (d + e * v)) = q at *
    field_simp
    ring
  have hwd : HasDerivAt (fun v => 1 + -Complex.exp (-(2 * Complex.I * (d + e * v)))) _ t := (show DifferentiableAt ℂ (fun v => 1 + -Complex.exp (-(2 * Complex.I * (d + e * v)))) t by fun_prop).hasDerivAt
  have hgd : HasDerivAt (fun v => -(Complex.I * (d + e * v))) _ t := (show DifferentiableAt ℂ (fun v => -(Complex.I * (d + e * v))) t by fun_prop).hasDerivAt
  have key := hasDerivAt_exponential_quotient_inv E (p := p) hwd hgd hSe hS hwt
  have he : ∀ᶠ x in 𝓝 t, ¬Complex.exp (-(Complex.I * p * (d + e * x))) = 0 ∨ (PowerExt.complexWith E).powDefined (Complex.exp (-(Complex.I * p * (d + e * x)))) (-1) :=
    .of_forall fun v => .inl (Complex.exp_ne_zero _)
  have hwn' := hwn.mono fun v h => (.inl h : _ ∨ (PowerExt.complexWith E).powDefined ((PowerExt.complexWith E).pow (1 + -Complex.exp (-(2 * Complex.I * (d + e * v)))) p) (-1))
  have hw1 : (1 + -Complex.exp (-(2 * Complex.I * (d + e * t)))) ^ p ≠ 0 := hw0
  have he0 := Complex.exp_ne_zero (-(Complex.I * p * (d + e * t)))
  refine ⟨⟨hF1, hwp, hwn'⟩, fun Φ hΦ => ⟨⟨⟨hwp, hFf, hF2⟩, he⟩, ?_⟩⟩
  refine ((key.fun_mul hΦ).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · rw [show p * (-(Complex.I * (d + e * t))) = -(Complex.I * p * (d + e * t)) by ring]
    generalize Complex.exp (-(Complex.I * p * (d + e * t))) = z at *
    generalize (1 + -Complex.exp (-(2 * Complex.I * (d + e * t)))) ^ p = w at *
    field_simp
    ring
  · beta_reduce
    rw [show p * (-(Complex.I * (d + e * v))) = -(Complex.I * p * (d + e * v)) by ring]
    ring

end OSR.Rubi.S4_7_7
