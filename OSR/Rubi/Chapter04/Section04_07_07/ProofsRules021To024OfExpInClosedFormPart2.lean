module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_07.StatedRules021To024
public import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.Hypergeometric2F1Exp
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.7: proofs (core v2 layout, docs/core-v2.md)

`∫ F^(c (a + b x)) sec(d + e x)^n dx` and its `csc` form for an integer `n < 0`, over ℂ: `₂F₁` is a
polynomial in `e^(2 i (d + e x))`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

theorem rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.cos u = (I.exp (ι * u) + (I.exp (ι * u))⁻¹) * 2⁻¹)
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate.conditions rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate.body
        rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate.result := by
  intro env hcs' t hF
  simp [rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n, env "k" = k at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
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
  have h := (H.hasDerivAt_exp_mul_pow_mul_hypergeometric A C hj (σ := -1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ (by ring) hw lF e1).const_mul
      (P.pow (2 : 𝕜) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ h20, by assumption⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
      .of_forall fun v => Hypergeometric2F1DerivativeLaws.domain_of_negative_integer_parameter hj hκ (by ring)⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne (ι * (d + k * I.pi + e * t))
    have e3 : I.exp (2 * (ι * (d + k * I.pi + e * t))) = I.exp (ι * (d + k * I.pi + e * t)) ^ 2 :=
        by rw [two_mul, C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.sec_eq, hcs, e3, ex, ← e1]
    rw [inv_half_add_inv_zpow E0, neg_one_mul, sub_neg_eq_add]
    field_simp
  · dsimp only
    rw [s1, s2]
    ring_nf

/-- RUBI 4.7.7 #19 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate.heads rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate.heads, rubi04_07_07Rule021ExpTimesSecPowerClosedForm.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate.heads, rubi04_07_07Rule021ExpTimesSecPowerClosedForm.heads]) _ rfl
    simp only [HeadInterpretation.GivesMeaning, Heads.imaginaryUnit] at h1
    exact rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi04_07_07Rule021ExpTimesSecPowerClosedFormNondegenerate.heads, rubi04_07_07Rule021ExpTimesSecPowerClosedForm.heads]) hE)
          (TrigAndExpLaws.complexWithHeads E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.cos u = _ from by
        change Complex.cos u = (Complex.exp (Complex.I * u) + (Complex.exp (Complex.I * u))⁻¹) * 2⁻¹
        rw [Complex.cos, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k h => by simpa using h.2) (fun k u => Complex.exp_int_mul u k)⟩

theorem rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.cos u = (I.exp (ι * u) + (I.exp (ι * u))⁻¹) * 2⁻¹)
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate.conditions rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate.body
        rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate.result := by
  intro env hcs' t hF
  simp [rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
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
  have hw : HasDerivAt (fun v => ι * (d + e * v)) (ι * e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d)).const_mul ι
  have s1 : ∀ v, I.exp (j * (ι * (d + e * v))) = I.exp (ι * j * (d + e * v)) := fun v => by
    rw [show j * (ι * (d + e * v)) = ι * j * (d + e * v) by ring]
  have s2 : ∀ v, I.exp (2 * (ι * (d + e * v))) = I.exp (2 * ι * (d + e * v)) := fun v => by
    rw [show 2 * (ι * (d + e * v)) = 2 * ι * (d + e * v) by ring]
  have h := (H.hasDerivAt_exp_mul_pow_mul_hypergeometric A C hj (σ := -1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ (by ring) hw lF e1).const_mul
      (P.pow (2 : 𝕜) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ h20, by assumption⟩, lF, .inl hD⟩, ⟨lF, .inl he⟩,
      .of_forall fun v => Hypergeometric2F1DerivativeLaws.domain_of_negative_integer_parameter hj hκ (by ring)⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne (ι * (d + e * t))
    have e3 : I.exp (2 * (ι * (d + e * t))) = I.exp (ι * (d + e * t)) ^ 2 := by rw [two_mul,
        C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.sec_eq, hcs, e3, ex, ← e1]
    rw [inv_half_add_inv_zpow E0, neg_one_mul, sub_neg_eq_add]
    field_simp
  · dsimp only
    rw [s1, s2]
    ring_nf

/-- RUBI 4.7.7 #20 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate.heads rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate.heads, rubi04_07_07Rule022ExpTimesSecPowerClosedForm.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate.heads, rubi04_07_07Rule022ExpTimesSecPowerClosedForm.heads]) _ rfl
    simp only [HeadInterpretation.GivesMeaning, Heads.imaginaryUnit] at h1
    exact rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi04_07_07Rule022ExpTimesSecPowerClosedFormNondegenerate.heads, rubi04_07_07Rule022ExpTimesSecPowerClosedForm.heads]) hE)
          (TrigAndExpLaws.complexWithHeads E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.cos u = _ from by
        change Complex.cos u = (Complex.exp (Complex.I * u) + (Complex.exp (Complex.I * u))⁻¹) * 2⁻¹
        rw [Complex.cos, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k h => by simpa using h.2) (fun k u => Complex.exp_int_mul u k)⟩

theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.sin u = -ι * ((I.exp (ι * u) - (I.exp (ι * u))⁻¹) * 2⁻¹))
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.conditions rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.body
        rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.result := by
  intro env hcs' t hF
  simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n, env "k" = k at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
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
  have h := (H.hasDerivAt_exp_mul_pow_mul_hypergeometric A C hj (σ := 1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ (by ring) hw lF e1).const_mul
      (P.pow (-(2 * ι)) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ (neg_ne_zero.2 (mul_ne_zero h20 ι0)), by assumption⟩, lF, .inl hD⟩,
        ⟨lF, .inl he⟩,
      .of_forall fun v => Hypergeometric2F1DerivativeLaws.domain_of_negative_integer_parameter hj hκ (by ring)⟩, ?_⟩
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

/-- RUBI 4.7.7 #21 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.heads rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads]) _ rfl
    simp only [HeadInterpretation.GivesMeaning, Heads.imaginaryUnit] at h1
    exact rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi04_07_07Rule023ExpTimesCscPowerClosedFormNondegenerate.heads, rubi04_07_07Rule023ExpTimesCscPowerClosedForm.heads]) hE)
          (TrigAndExpLaws.complexWithHeads E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.sin u = _ from by
        change Complex.sin u = -Complex.I * ((Complex.exp (Complex.I * u) - (Complex.exp (Complex.I
            * u))⁻¹) * 2⁻¹)
        rw [Complex.sin, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k h => by simpa using h.2) (fun k u => Complex.exp_int_mul u k)⟩

theorem rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (H : Hypergeometric2F1DerivativeLaws I P F Off) (C : TrigAndExpLaws I) {ι : 𝕜} (hι : ι ^ 2 = -1)
    (hi : I.ext.head ⟨"nums1", "i"⟩ [] = ι) (hid : I.ext.headDefined ⟨"nums1", "i"⟩ [])
    (hcs : ∀ u, I.sin u = -ι * ((I.exp (ι * u) - (I.exp (ι * u))⁻¹) * 2⁻¹))
    (neg : ∀ k : ℤ, I.lt (k : 𝕜) 0 → k < 0) (ex : ∀ (k : ℤ) (u : 𝕜), I.exp (k * u) = I.exp u ^ k) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.conditions rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.body
        rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.result := by
  intro env hcs' t hF
  simp [rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, H.head, H.dom,
      I.toInt?_eq,
    K.pow_neg_one, hi, hid] at hcs' hF ⊢
  generalize env "F" = Fb, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "n"
      = n at *
  casesm* _ ∧ _
  obtain ⟨j, rfl⟩ : ∃ j : ℤ, n = j := by assumption
  have hj := neg j (by assumption)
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
  have hw : HasDerivAt (fun v => ι * (d + e * v)) (ι * e) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add (d)).const_mul ι
  have s1 : ∀ v, I.exp (j * (ι * (d + e * v))) = I.exp (ι * j * (d + e * v)) := fun v => by
    rw [show j * (ι * (d + e * v)) = ι * j * (d + e * v) by ring]
  have s2 : ∀ v, I.exp (2 * (ι * (d + e * v))) = I.exp (2 * ι * (d + e * v)) := fun v => by
    rw [show 2 * (ι * (d + e * v)) = 2 * ι * (d + e * v) by ring]
  have h := (H.hasDerivAt_exp_mul_pow_mul_hypergeometric A C hj (σ := 1) (a := a) (b := b) (c := c)
    (γ := 1 + j * 2⁻¹ + -(ι * b * c * I.ln Fb * (e⁻¹ * 2⁻¹))) hκ (by ring) hw lF e1).const_mul
      (P.pow (-(2 * ι)) j * (ι * e * j + b * c * I.ln Fb)⁻¹)
  refine ⟨by
    refine ⟨⟨⟨K.int_defined _ _ (neg_ne_zero.2 (mul_ne_zero h20 ι0)), by assumption⟩, lF, .inl hD⟩,
        ⟨lF, .inl he⟩,
      .of_forall fun v => Hypergeometric2F1DerivativeLaws.domain_of_negative_integer_parameter hj hκ (by ring)⟩, ?_⟩
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · have E0 := C.exp_ne (ι * (d + e * t))
    have e3 : I.exp (2 * (ι * (d + e * t))) = I.exp (ι * (d + e * t)) ^ 2 := by rw [two_mul,
        C.exp_add, sq]
    rw [K.pow_int, K.pow_int, ← Int.cast_neg, K.pow_int, C.csc_eq, hcs, e3, ex, ← e1]
    rw [mul_inv, mul_zpow, sub_eq_add_neg (I.exp _), inv_half_sub_inv_zpow E0, one_mul,
      show (-ι)⁻¹ = ι by field_simp; linear_combination -hι,
      show -(2 * ι) = ι * -2 by ring, mul_zpow]
    field_simp
  · dsimp only
    rw [s1, s2]
    ring_nf

/-- RUBI 4.7.7 #22 for `n < 0` and `n/2 - i b c Log[F]/(2 e)` that is not `0, -1, -2, …`, over ℂ. -/
theorem rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.heads rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.heads, rubi04_07_07Rule024ExpTimesCscPowerClosedForm.heads, Heads.imaginaryUnit,
      Heads.hypergeometric2F1],
    fun E hE => by
    have h1 := hE Heads.imaginaryUnit (by simp [rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.heads, rubi04_07_07Rule024ExpTimesCscPowerClosedForm.heads]) _ rfl
    simp only [HeadInterpretation.GivesMeaning, Heads.imaginaryUnit] at h1
    exact rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi04_07_07Rule024ExpTimesCscPowerClosedFormNondegenerate.heads, rubi04_07_07Rule024ExpTimesCscPowerClosedForm.heads]) hE)
          (TrigAndExpLaws.complexWithHeads E)
      Complex.I_sq (h1 []).1 ((h1 []).2.2 rfl) (fun u => show Complex.sin u = _ from by
        change Complex.sin u = -Complex.I * ((Complex.exp (Complex.I * u) - (Complex.exp (Complex.I
            * u))⁻¹) * 2⁻¹)
        rw [Complex.sin, ← Complex.exp_neg, mul_comm Complex.I u, neg_mul]
        ring)
      (fun k h => by simpa using h.2) (fun k u => Complex.exp_int_mul u k)⟩

end

end OSR.Rubi
