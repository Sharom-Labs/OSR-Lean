module

public import OSR.FractionalPower.PrincipalValues.Statement

public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules021To024
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.Hypergeometric2F1Exp
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigSubstitution

@[expose] public section
noncomputable section

/-! # Exponential secant and cosecant primitives on the hypergeometric slit -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- Use the literal hypergeometric slit instead of a negative-order selector. -/
def rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit : CalculusRule := { rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate with
  id := "integration.rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:21"
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.app2 .mul (.int 2) (.head ⟨"nums1", "i"⟩ (.args []))) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "k") (.const .pi))) (.app2 .mul (.var "e") (.var "x")))))))]
  conditions := [.int (.var "n"), .ne (.var "e") (.int 0),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0))] }

noncomputable def rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.heads : List HeadSemantics := rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads

private theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.sin u = -ι * ((I.exp (ι * u) - (I.exp (ι * u))⁻¹) * 2⁻¹))
    (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    ∀ env : String → 𝕜, (∀ c ∈ rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.conditions, ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.body ∧
        ((∀ e ∈ rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.offCutComplex, DefinedWithPowers I P (Function.update env "x" v) e ∧
          Off (1 - evalWithPowers I P (Function.update env "x" v) e)) ∨ IsNonpositiveInteger (env "n"))) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.result)
        (evalWithPowers I P (Function.update env "x" t) rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.body) t := by
  intro env hcs' t hF
  simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit, rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid, -eventually_and] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n, env "k" = k at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have he : e ≠ 0 := by assumption
  have h20 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have ι0 : ι ≠ 0 := fun h => by rw [h] at hι; simp at hι
  have hB : ((I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      ∀ x : ℤ, ¬j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹)) = x) ∨
      (I.lnDefined Fb ∧ (¬e = 0 ∨ P.powDefined (2 * e) (-1))) ∧
      I.lt 0 (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) := by assumption
  have lF : I.lnDefined Fb := hB.elim (fun h => h.1.1) fun h => h.1.1
  have hκ : ¬IsNonpositiveInteger (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) :=
    hB.elim (fun h => Hypergeometric2F1DerivativeLaws.not_isNonpositiveInteger_of_ne_intCast h.2) fun h => H.pos _ h.2
  clear hB
  have e1 : ι * e * j + b * c * I.ln Fb =
      (j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) * (2 * (ι * e)) := by
    field_simp
    linear_combination b * c * I.ln Fb * hι
  have hD : ι * e * j + b * c * I.ln Fb ≠ 0 := by
    rw [e1]
    exact mul_ne_zero (fun h => hκ ⟨0, by rw [h]; simp⟩) (mul_ne_zero h20 (mul_ne_zero ι0 he))
  have hw : HasDerivAt (fun v => ι * (d + k * I.pi + e * v)) (ι * e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d + k * I.pi)).const_mul ι
  have s1 : ∀ v, I.exp (j * (ι * (d + k * I.pi + e * v))) = I.exp (ι * k * j * I.pi) * I.exp (ι * j
      * (d + e * v)) := fun v => by
    rw [show j * (ι * (d + k * I.pi + e * v)) = ι * k * j * I.pi + ι * j * (d + e * v) by ring,
        C.exp_add]
  have s2 : ∀ v, I.exp (2 * (ι * (d + k * I.pi + e * v))) = I.exp (2 * ι * k * I.pi) * I.exp (2 * ι
      * (d + e * v)) := fun v => by
    rw [show 2 * (ι * (d + k * I.pi + e * v)) = 2 * ι * k * I.pi + 2 * ι * (d + e * v) by ring,
        C.exp_add]
  have hcut : ∀ᶠ v in 𝓝 t, Off (1 * I.exp (2 * (ι * (d + k * I.pi + e * v)))) ∨ IsNonpositiveInteger (j : 𝕜) := hF.mono fun v hv => hv.2.imp_left fun h => by
    convert h using 1; ring_nf
  have h := (H.hasDerivAt_exp_mul_pow_mul_hypergeometric_on_domain A C (t := t) (w := (fun v => ι * (d + k * I.pi + e * v))) (σ := 1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ hcut.self_of_nhds (by ring) hw lF e1).const_mul
      (P.pow (-(2 * ι)) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine (hF.and hcut).mono fun v hv => ⟨⟨⟨K.int_defined _ _ (neg_ne_zero.2 (mul_ne_zero h20 ι0)), hv.1.1.1⟩, lF, .inl hD⟩,
        ⟨lF, .inl he⟩,
      .inl ⟨by ring, hκ, hv.2.imp_left (by intro h; convert h using 1; rw [s2]; ring)⟩⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne (ι * (d + k * I.pi + e * t))
    have e3 : I.exp (2 * (ι * (d + k * I.pi + e * t))) = I.exp (ι * (d + k * I.pi + e * t)) ^ 2 :=
        by rw [two_mul, C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.csc_eq, hcs, e3, ex, ← e1]
    rw [mul_inv, mul_zpow, sub_eq_add_neg (I.exp _), inv_half_sub_inv_zpow E0, one_mul,
      show (-ι)⁻¹ = ι by field_simp; linear_combination -hι,
      show -(2 * ι) = ι * -2 by ring, mul_zpow]
    field_simp
  · dsimp only
    rw [s1, s2]
    ring_nf


private theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit_thin (E : HeadInterpretation ℂ)
    (hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I)
    (hid : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ []) :
    BranchCutsAreThin _ (PowerExtension.complexWithHeads E) "x" rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.conditions rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.body rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have hef : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
  refine ⟨.of_forall fun v => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi, hid], ?_⟩
  have h := hasNonzeroDerivativeNear_of_hasDerivAt (t := t) (fun v =>
    ((((((hasDerivAt_id v).const_mul (env "e")).const_add (env "d" + env "k" * (Real.pi : ℂ))).const_mul Complex.I).const_mul 2).cexp.const_mul (-1)).const_add 1)
    (.of_forall fun v => by simp [hef, Complex.exp_ne_zero, Complex.I_ne_zero])
  refine h.congr_near (.of_forall fun v => ?_)
  simp only [evalWithPowers, evalArgumentsWithPowers, hi, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, id]
  simp only [show (FieldInterpretation.complex.withHeadInterpretation E).exp = Complex.exp from rfl,
    show (FieldInterpretation.complex.withHeadInterpretation E).pi = (Real.pi : ℂ) from rfl]
  push_cast
  ring_nf



theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.heads rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads]) _ rfl
    simp only [HeadInterpretation.GivesMeaning, Heads.imaginaryUnit] at h1
    refine ⟨rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit_thin E (h1 []).1 ((h1 []).2.2 rfl), ?_⟩
    refine antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane (fun env hc t hF => ?_)
    refine rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads]) hE)
          (TrigAndExpLaws.complexWithHeads E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.sin u = _ from by
        change Complex.sin u = -Complex.I * ((Complex.exp (Complex.I * u) - (Complex.exp (Complex.I
            * u))⁻¹) * 2⁻¹)
        rw [Complex.sin, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k u => Complex.exp_int_mul u k) env hc t (hF.mono fun v hv => ⟨hv.1, .inl fun e he =>
        let hh := hv.2 e he
        ⟨hh.1, by rw [sub_sub_cancel]; exact hh.2⟩⟩)⟩

/-- A terminating hypergeometric series has no argument cut, including at order zero. -/
def rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder : CalculusRule := { rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit with
  id := "integration.rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder"
  legacyId := some "rubi:4 Trig functions/4.7 Miscellaneous/4.7.7 F^(c (a+b x)) trig(d+e x)^n:21"
  offCutComplex := []
  conditions := [.int (.var "n"), .ne (.var "e") (.int 0),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "b")) (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.int 0)),
    .ge (.int 0) (.var "n")] }

noncomputable def rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder.heads : List HeadSemantics := rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads

theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder.heads rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads]) _ rfl
    simp only [HeadInterpretation.GivesMeaning, Heads.imaginaryUnit] at h1
    intro env hc t hF
    have hn := hc _ (List.mem_of_getElem? (i := 0) rfl)
    have hle := hc _ (List.mem_of_getElem? (i := 3) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_eq_some_iff] at hn hle
    obtain ⟨j, hj⟩ := hn
    have hterm : IsNonpositiveInteger (env "n") := by
      rw [hj]
      have hneg : j ≤ 0 := by
        have hh := hle.elim (fun h => le_of_lt h.2) (fun h => le_of_eq (by simpa using congrArg Complex.re h.symm))
        exact_mod_cast (show (j : ℝ) ≤ 0 from by simpa [hj] using hh)
      rcases lt_or_eq_of_le hneg with h | rfl
      · exact isNonpositiveInteger_of_neg h
      · exact ⟨0, by simp⟩
    refine rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads]) hE)
          (TrigAndExpLaws.complexWithHeads E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.sin u = _ from by
        change Complex.sin u = -Complex.I * ((Complex.exp (Complex.I * u) - (Complex.exp (Complex.I
            * u))⁻¹) * 2⁻¹)
        rw [Complex.sin, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k u => Complex.exp_int_mul u k) env (fun c hm => hc c (by
        simp only [rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit, rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder, List.mem_cons, List.mem_singleton] at hm ⊢
        tauto)) t (hF.mono fun v hv => ⟨hv, .inr hterm⟩)⟩

theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit.heads rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder.heads rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["c", "n"]
    [("F", [(["#e"], 1)]), ("a", [(["#i"], 1)]), ("b", [(["#i"], 1)])]
    rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

/-- At order one, the hypergeometric argument is nonreal on this source chart. -/
private theorem checked_instance_23 :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      head := fun _ _ => Complex.I
      headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit
    let env : String → ℂ := fun v => if v = "x" then 0 else if v = "d" then -(Real.pi : ℂ) / 4
      else if v = "k" then 1/2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  have he : Complex.exp (2 * Complex.I * ((Real.pi : ℂ) / 4)) = Complex.I := by
    rw [show 2 * Complex.I * ((Real.pi : ℂ) / 4) = (Real.pi : ℂ) / 2 * Complex.I by ring,
      Complex.exp_pi_div_two_mul_I]
  have hr : -(Real.pi : ℂ) / 4 + (1 / 2) * (Real.pi : ℂ) = (Real.pi : ℂ) / 4 := by ring
  have hc : Real.sin (Real.pi / 4) ≠ 0 ∧ Real.cos (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    exact ⟨by positivity, by positivity⟩
  have ht : Complex.sin ((Real.pi : ℂ) / 4) ≠ 0 := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.2 hc.1
  dsimp only
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩⟩
  · norm_num [rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      PowerExtension.complex, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, ← Complex.ofReal_div]
  · norm_num [rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit, rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      PowerExtension.complex, Complex.mem_slitPlane_iff, hr, ← Complex.ofReal_div, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ComplexFunctions.sec, ComplexFunctions.csc, ht]
    exact Or.inr ⟨1, by norm_num⟩
  · intro e hm
    obtain rfl := List.mem_singleton.1 hm
    norm_num [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, hr, he, Complex.mem_slitPlane_iff,
      Complex.mul_re, ← Complex.ofReal_div]

/-- The literal source and pole test have values at a negative odd order. -/
private theorem checked_terminating_instance_23 :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      head := fun _ _ => Complex.I
      headDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder
    let env : String → ℂ := fun v => if v = "x" then 0 else if v = "d" then -(Real.pi : ℂ) / 4
      else if v = "k" then 1/2 else if v = "n" then -1 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env r.body := by
  have hr : -(Real.pi : ℂ) / 4 + (1 / 2) * (Real.pi : ℂ) = (Real.pi : ℂ) / 4 := by ring
  have hc : Real.sin (Real.pi / 4) ≠ 0 ∧ Real.cos (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    exact ⟨by positivity, by positivity⟩
  have ht : Complex.sin ((Real.pi : ℂ) / 4) ≠ 0 := by
    rw [show (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.2 hc.1
  dsimp only
  refine ⟨?_, ?_⟩
  · norm_num [rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      PowerExtension.complex, Complex.cpow_neg_one, Complex.mem_slitPlane_iff, ← Complex.ofReal_div, intValue?_eq_some_iff]
    intro k hk
    have hk' := congrArg Complex.re hk
    norm_num at hk'
    have hk2 : (k : ℝ) * 2 = -1 := by linarith
    have hki : k * 2 = -1 := by exact_mod_cast hk2
    omega
  · norm_num [rubi04_07_07Rule023ExpTimesCscPowerClosedFormAtTerminatingOrder, rubi04_07_07Rule023ExpTimesCscPowerClosedFormOnHypergeometricSlit, rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      PowerExtension.complex, Complex.mem_slitPlane_iff, hr, ← Complex.ofReal_div, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
      ComplexFunctions.sec, ComplexFunctions.csc, ht]
    exact Or.inr ⟨-1, by norm_num⟩

end

end OSR.Rubi
